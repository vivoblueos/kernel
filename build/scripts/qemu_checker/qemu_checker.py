#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# Copyright (c) 2025 vivo Mobile Communication Co., Ltd.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#       http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

import os
import sys
import re
import subprocess
import shlex
import shutil
import tempfile
import logging
import argparse
import asyncio

LOGGER = logging.getLogger(__name__)
LOGGER.setLevel(logging.INFO)

# Lines emitted by the runner (`dd`) or by QEMU itself rather than by the
# guest. They do not prove that the kernel reached userspace, so counting them
# as progress would suppress the no-guest-output retry when an otherwise
# silent boot merely printed a QEMU warning first.
_HOST_OUTPUT_PATTERNS = (
    re.compile(r'^\d+\+\d+ records (in|out)$'),
    re.compile(r'^\d+ bytes \([^)]*\) copied,'),
    re.compile(r'^qemu(?:-[a-z0-9_-]+)?:'),
)


def is_host_output(line):
    stripped = line.strip()
    return any(pattern.match(stripped) for pattern in _HOST_OUTPUT_PATTERNS)


class Rule(object):

    def __init__(self, pattern, action, priority=0):
        self.pattern = pattern
        self.action = action
        self.priority = priority


class AssertFailException(Exception):
    pass


class GuestPanicException(AssertFailException):
    pass


class AssertSuccNotifier(Exception):
    pass


class Action(object):

    def __init__(self):
        pass

    def take(self, checker, line):
        pass


class CheckFail(Action):

    def take(self, checker, line):
        checker.add_fail_line(line)


class CheckSucc(Action):

    def take(self, checker, line):
        checker.add_succ_line(line)


class AssertFail(Action):

    def take(self, checker, line):
        checker.add_fail_line(line)
        raise AssertFailException()


class AssertSucc(Action):

    def take(self, checker, line):
        checker.add_succ_line(line)
        raise AssertSuccNotifier()


class GuestPanic(AssertFail):

    def take(self, checker, line):
        checker.add_fail_line(line)
        raise GuestPanicException()


class Checker(object):

    def __init__(self, script, test_dir):
        self.script = os.path.abspath(script)
        self.timeout = 1 << 30
        self.total_timeout = 1 << 30
        self.timed_out = False
        # Guest output observed after the launcher's own `dd`/setup lines.
        # Used to distinguish a starved emulator that never reached the guest
        # from a guest that made progress and then hung inside a test.
        self.guest_output_lines = 0
        self.rules = []
        self.succ_lines = []
        self.fail_lines = []
        self.counters = []
        # When true, stop successfully only after every COUNT directive has
        # reached its expected value. Unlike ASSERT-SUCC this does not stop at
        # the first matching line, which matters when a test waits for several
        # independently scheduled threads to print their completion lines.
        self.succeed_on_counts = False
        self.test_dir = os.path.abspath(test_dir)
        # A Rust panic is always terminal for a QEMU check. Detect the standard
        # panic preamble independently of per-test directives so a halted guest
        # is reported as the real failure instead of an inactivity timeout.
        self.add_rule(re.compile(r'(^|\s)panicked at\s'), GuestPanic(), 4)

    def add_succ_line(self, line):
        self.succ_lines.append(line)
        return self

    def add_fail_line(self, line):
        self.fail_lines.append(line)
        return self

    def add_check_succ(self, pattern):
        self.add_rule(pattern, CheckSucc(), 0)
        return self

    def add_check_fail(self, pattern):
        self.add_rule(pattern, CheckFail(), 1)
        return self

    def add_assert_succ(self, pattern):
        self.add_rule(pattern, AssertSucc(), 2)
        return self

    def add_assert_fail(self, pattern):
        self.add_rule(pattern, AssertFail(), 3)
        return self

    def add_count(self, pattern, expected):
        self.counters.append([pattern, expected, 0])
        return self

    def set_succeed_on_counts(self, enabled):
        self.succeed_on_counts = enabled
        return self

    def add_rule(self, pattern, action, priority):
        self.rules.append(Rule(pattern, action, priority))
        return self

    def set_newline_timeout(self, timeout):
        self.timeout = timeout
        return self

    def set_total_timeout(self, timeout):
        self.total_timeout = timeout
        return self

    def count_matches(self, line):
        for counter in self.counters:
            if counter[0].search(line):
                counter[2] += 1

    def counts_satisfied(self):
        satisfied = True
        for pattern, expected, seen in self.counters:
            if seen != expected:
                LOGGER.error('Count mismatch: %r expected %d lines, saw %d',
                             pattern.pattern, expected, seen)
                satisfied = False
        return satisfied

    def check(self, line):
        self.count_matches(line)
        for rule in self.rules:
            m = rule.pattern.search(line)
            if m:
                rule.action.take(self, line)

    def run_and_check(self):
        self.rules.sort(key=lambda x: x.priority, reverse=True)
        # Create test directory if it doesn't exist
        os.makedirs(self.test_dir, exist_ok=True)
        return asyncio.run(self.go())

    async def drain_panic_output(self, stream):
        # PanicInfo prints the location before the message. Give the guest a
        # bounded interval to finish its diagnostics before killing QEMU.
        try:
            async with asyncio.timeout(1):
                while True:
                    output_line = await stream.readline()
                    if not output_line:
                        break
                    output_line = output_line.decode(errors='replace')
                    sys.stdout.write(output_line)
                    sys.stdout.flush()
                    self.add_fail_line(output_line)
        except asyncio.TimeoutError:
            pass

    async def go(self):
        process = await asyncio.create_subprocess_exec(
            self.script,
            cwd=self.test_dir,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT)
        succ = False
        try:
            async with asyncio.timeout(delay=self.total_timeout):
                while True:
                    output_line = await asyncio.wait_for(
                        process.stdout.readline(), timeout=self.timeout)
                    if not output_line:
                        break
                    output_line = output_line.decode(errors='replace')
                    # Ignore the launcher's `dd` summary and QEMU's own
                    # warnings when deciding whether the guest made progress.
                    # A false positive here only suppresses a retry; it never
                    # changes an assertion verdict.
                    if not is_host_output(output_line):
                        self.guest_output_lines += 1
                    sys.stdout.write(output_line)
                    sys.stdout.flush()
                    try:
                        self.check(output_line)
                        if self.succeed_on_counts and self.counters and all(
                                seen >= expected
                                for _, expected, seen in self.counters):
                            succ = self.counts_satisfied()
                            break
                    except GuestPanicException:
                        await self.drain_panic_output(process.stdout)
                        LOGGER.error(
                            'Guest panic detected; stopping QEMU check')
                        succ = False
                        break
                    except AssertFailException:
                        succ = False
                        break
                    except AssertSuccNotifier:
                        # The terminal success line arrived: every COUNT
                        # directive must have seen exactly its expected number
                        # of matching lines over the whole run.
                        succ = not self.succeed_on_counts and self.counts_satisfied(
                        )
                        break
        except asyncio.TimeoutError:
            LOGGER.error('Check Timeout')
            self.timed_out = True
            succ = False
        try:
            process.kill()
        except Exception:
            pass
        finally:
            # Drain piped output so a paused StreamReader cannot prevent the
            # subprocess transport from closing after QEMU has been killed.
            await process.communicate()
        LOGGER.info('Successful lines:')
        for line in self.succ_lines:
            LOGGER.info(line.strip())
        LOGGER.info('Failed lines:')
        for line in self.fail_lines:
            LOGGER.info(line.strip())
        if succ:
            LOGGER.info('Passed check')
            return 0
        LOGGER.info('Failed check')
        return -1


CHECK_FAIL = re.compile(r'^//\s*CHECK-FAIL:\s*(.*)$')
CHECK_SUCC = re.compile(r'^//\s*CHECK-SUCC:\s*(.*)$')
ASSERT_FAIL = re.compile(r'^//\s*ASSERT-FAIL:\s*(.*)$')
ASSERT_SUCC = re.compile(r'^//\s*ASSERT-SUCC:\s*(.*)$')
COUNT = re.compile(r'^//\s*COUNT:\s*(.*?)\s*==\s*(\d+)\s*$')
SUCCEED_ON_COUNTS = re.compile(r'^//\s*SUCCEED-ON-COUNTS\s*$')
NEWLINE_TIMEOUT = re.compile(r'^//\s*NEWLINE-TIMEOUT:\s*(\d+)$')
TOTAL_TIMEOUT = re.compile(r'^//\s*TOTAL-TIMEOUT:\s*(\d+)$')


class DirectiveParser(object):

    def __init__(self, checker):
        self.checker = checker

    def parse(self, filename):
        with open(filename) as f:
            for line in f:
                m = CHECK_FAIL.match(line)
                if m:
                    self.checker.add_check_fail(re.compile(m.group(1)))
                    continue
                m = CHECK_SUCC.match(line)
                if m:
                    self.checker.add_check_succ(re.compile(m.group(1)))
                    continue
                m = ASSERT_FAIL.match(line)
                if m:
                    self.checker.add_assert_fail(re.compile(m.group(1)))
                    continue
                m = ASSERT_SUCC.match(line)
                if m:
                    self.checker.add_assert_succ(re.compile(m.group(1)))
                    continue
                m = COUNT.match(line)
                if m:
                    self.checker.add_count(re.compile(m.group(1)),
                                           int(m.group(2)))
                    continue
                if SUCCEED_ON_COUNTS.match(line):
                    self.checker.set_succeed_on_counts(True)
                    continue
                m = NEWLINE_TIMEOUT.match(line)
                if m:
                    self.checker.set_newline_timeout(int(m.group(1)))
                    continue
                m = TOTAL_TIMEOUT.match(line)
                if m:
                    self.checker.set_total_timeout(int(m.group(1)))
                    continue
                break
        return True


# A launch that printed no guest output at all never reached the kernel, so it
# carries no verdict about the code under test. Shared CI hosts are the usual
# cause: the build competes for the same cores, and 4 TCG vCPUs starved of host
# CPU hang the SMP boot path before the first line (see
# build/boards/qemu_riscv64.gni). Measured runs need up to three launches before
# one is scheduled cleanly, so budget four.
MAX_LAUNCH_ATTEMPTS = 4


def run_and_check(config):
    # Only a silent launch is retried. If the guest already printed progress
    # and then went quiet, a retry would only hide a possible hang, so fail
    # immediately. Panics, assertion failures and count mismatches are verdicts
    # and are never retried.
    for attempt in range(MAX_LAUNCH_ATTEMPTS):
        checker = Checker(config.s, config.t)
        directive_parser = DirectiveParser(checker)
        if not directive_parser.parse(config.check_file):
            return -1
        status = checker.run_and_check()
        if status == 0 or not checker.timed_out:
            return status
        if checker.guest_output_lines != 0:
            LOGGER.error(
                'Not retrying: the guest produced %d output line(s) before '
                'the timeout', checker.guest_output_lines)
            return status
        LOGGER.warning(
            'Retrying the check after a timeout with no guest output '
            '(attempt %d)', attempt + 1)
    return -1


def main():
    parser = argparse.ArgumentParser(
        description='QEMU checker for BlueOS kernel')
    parser.add_argument('-s', help='The qemu runner script', required=True)
    parser.add_argument('-t', help='The test directory', required=True)
    parser.add_argument(
        'check_file',
        help='File containing check directives',
    )

    config = parser.parse_args()
    return run_and_check(config)


if __name__ == '__main__':
    sys.exit(main())
