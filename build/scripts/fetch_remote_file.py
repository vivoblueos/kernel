#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# Copyright (c) 2026 vivo Mobile Communication Co., Ltd.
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

import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import urllib.request


def fetch(url: str, output: str, expected_sha256: str) -> None:
    dest_dir = os.path.dirname(os.path.abspath(output))
    os.makedirs(dest_dir, exist_ok=True)
    tmp_path = f"{output}.{os.getpid()}.tmp"
    try:
        # Prefer the system curl: it honours the host trust store and proxy
        # settings (e.g. a corporate CA), which urllib does not.
        curl = shutil.which("curl")
        if curl is not None:
            subprocess.run(
                [
                    curl,
                    "--fail",
                    "--location",
                    "--retry",
                    "5",
                    "--silent",
                    "--show-error",
                    "--output",
                    tmp_path,
                    url,
                ],
                check=True,
            )
        else:
            urllib.request.urlretrieve(url, tmp_path)
        digest = hashlib.sha256()
        with open(tmp_path, "rb") as downloaded:
            for block in iter(lambda: downloaded.read(1024 * 1024), b""):
                digest.update(block)
        actual_sha256 = digest.hexdigest()
        if actual_sha256 != expected_sha256.lower():
            raise ValueError(f"SHA-256 mismatch: expected {expected_sha256}, "
                             f"got {actual_sha256}")
        os.replace(tmp_path, output)
    except Exception as exc:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)
        raise SystemExit(f"Failed to download {url}: {exc}") from exc


def main():
    parser = argparse.ArgumentParser(
        description="Download a remote file as a GN action output")
    parser.add_argument("--url", required=True, help="Remote file URL")
    parser.add_argument("--sha256",
                        required=True,
                        help="Expected SHA-256 digest")
    parser.add_argument("--output",
                        required=True,
                        help="Local destination path")
    args = parser.parse_args()
    fetch(args.url, args.output, args.sha256)
    return 0


if __name__ == '__main__':
    sys.exit(main())
