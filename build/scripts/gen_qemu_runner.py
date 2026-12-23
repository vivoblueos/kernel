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
import argparse
import shlex

GEN_INITRD_ARGS = r"""
initrd={initrd}
if [ "$1" = "--initrd" ]; then
  if [ "$#" -lt 2 ]; then
    echo "Missing image after --initrd" >&2
    exit 2
  fi
  initrd="$2"
  shift 2
fi
if [ ! -f "$initrd" ]; then
  echo "Initrd not found: $initrd" >&2
  exit 2
fi
block_args+=(-initrd "$initrd")
"""

GEN_BLOCK_ARGS = r"""
block_img={block_img}
snapshot=,snapshot=on
if [ "$#" -gt 0 ]; then
  if [ "$#" -ne 2 ] || [ "$1" != "--block-img" ]; then
    echo "Usage: $0 [--block-img <image>]" >&2
    exit 2
  fi
  block_img="$2"
  snapshot=""
{create_default}
fi
if [ ! -f "$block_img" ]; then
  echo "Block image not found: $block_img" >&2
  exit 2
fi
block_args+=(-drive "file=${{block_img//,/,,}},if=none,format=raw${{snapshot}},id=hd")
"""

CREATE_DEFAULT_BLOCK_IMG = """else
  rm -f -- "$block_img" || exit 1
  dd if=/dev/zero of="$block_img" bs=1M count={block_size} || exit 1"""

TEST = r"""
exec {qemu} {semihosting} -M {machine} {qemu_args} "${{block_args[@]}}" {net_args} -kernel {image} -nographic -serial \
       file:{logfile} -d int,cpu_reset,guest_errors,unimp -D {syslog}
"""

DBG = r"""
exec {qemu} {semihosting} -M {machine} {qemu_args} "${{block_args[@]}}" {net_args} -kernel {image} -nographic -s -S
"""

DEFAULT = r"""
exec {qemu} {semihosting} -M {machine} {qemu_args} "${{block_args[@]}}" {net_args} -kernel {image} -nographic
"""


def do_gen(config, template, suffix='', need_log=False):
    out_file = os.path.join(config.out_dir, f'{config.name}-qemu{suffix}.sh')
    logfile = None
    if need_log:
        logfile = os.path.abspath(
            os.path.join(config.out_dir, f'{config.name}-qemu{suffix}.log'))
        syslog = os.path.abspath(
            os.path.join(config.out_dir, f'{config.name}-qemu{suffix}.syslog'))
    machine = config.machine
    with open(out_file, 'w') as f:
        f.write("#!/bin/bash\n")

        f.write('block_args=()\n')
        if config.initrd:
            f.write(GEN_INITRD_ARGS.format(
                initrd=shlex.quote(os.path.abspath(config.initrd))))
        block_img = config.prebuilt_block_img or config.block_img
        optional_disk = (config.optional_block and config.block_img
                         and not config.preserve_block_img
                         and not config.prebuilt_block_img)
        if optional_disk:
            f.write('if [ "$#" -gt 0 ]; then\n')
        if block_img:
            create_default = ''
            if not (optional_disk or config.prebuilt_block_img
                    or config.preserve_block_img):
                os.makedirs(os.path.dirname(block_img) or '.', exist_ok=True)
                create_default = CREATE_DEFAULT_BLOCK_IMG.format(
                    block_size=config.block_size)
            f.write(
                GEN_BLOCK_ARGS.format(block_img=shlex.quote(block_img),
                                      create_default=create_default))

        if config.block_args:
            block_args = ' '.join(
                shlex.quote(arg) for arg in shlex.split(config.block_args))
            f.write(f'block_args+=({block_args})\n')

        if optional_disk:
            f.write('fi\n')
        if config.initrd and not block_img:
            f.write('if [ "$#" -ne 0 ]; then\n'
                    '  echo "Usage: $0 [--initrd <image>]" >&2\n'
                    '  exit 2\n'
                    'fi\n')

        if not need_log:
            f.write(
                template.format(
                    qemu=config.qemu,
                    semihosting='' if not config.semihosting else
                    '-accel tcg -semihosting-config enable=on',
                    machine=machine,
                    qemu_args='' if not config.qemu_args else config.qemu_args,
                    net_args='' if not config.net_args else config.net_args,
                    image=os.path.abspath(config.image)))
        else:
            f.write(
                template.format(
                    qemu=config.qemu,
                    machine=machine,
                    semihosting='' if not config.semihosting else
                    '-accel tcg -semihosting-config enable=on',
                    qemu_args='' if not config.qemu_args else config.qemu_args,
                    net_args='' if not config.net_args else config.net_args,
                    logfile=logfile,
                    syslog=syslog,
                    image=os.path.abspath(config.image)))
    os.chmod(out_file, 0o755)
    print(f'Generated {out_file}')


def gen(config):
    do_gen(config, TEST, suffix='-test', need_log=True)
    do_gen(config, DBG, suffix='-dbg')
    do_gen(config, DEFAULT)


def main():
    parser = argparse.ArgumentParser(
        description='Generate QEMU runner script for BlueOS kernel image')
    parser.add_argument("--qemu",
                        help="Executable of QEMU emulator",
                        required=True)
    parser.add_argument("--machine",
                        help="Select emulated machine",
                        required=True)
    parser.add_argument("--name",
                        help="The id of the output script",
                        required=True)
    parser.add_argument("--out_dir", help="Output directory", required=True)
    parser.add_argument("--qemu_args", help="Extra qmeu args", default="")
    parser.add_argument("--initrd", help="Raw root filesystem image", default="")
    parser.add_argument("--optional_block", action="store_true",
                        help="Only attach a disk with --block-img")
    parser.add_argument("--block_img", help="Add block image", default="")
    parser.add_argument(
        "--preserve_block_img",
        help="Attach an existing block image without recreating it",
        action='store_true',
        default=False)
    parser.add_argument("--prebuilt_block_img",
                        help="Use a pre-populated block image verbatim "
                        "(no dd); content placed at build time survives",
                        default="")
    parser.add_argument("--block_size",
                        help="Specify block image size",
                        type=int,
                        default=32)
    parser.add_argument("--block_args",
                        help="Args for block device",
                        default="")
    parser.add_argument("--net_args", help="Network args", default="")
    parser.add_argument("--semihosting",
                        help="Enable semihosting",
                        action='store_true',
                        default=False)
    parser.add_argument("image", help="Image file path")
    config = parser.parse_args()
    return gen(config)


if __name__ == '__main__':
    sys.exit(main())
