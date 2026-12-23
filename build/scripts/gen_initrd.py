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

"""Create the small native arm64 boot filesystem with e2fsprogs."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("init", type=Path)
    parser.add_argument("app", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.output.parent) as tmp:
        root = Path(tmp) / "root"
        files = [(args.init, "sbin/init"), (args.app, "bin/exec_app")]
        for source, name in files:
            dest = root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(source, dest)
        image = Path(tmp) / "rootfs.ext4"
        subprocess.run(
            ["mkfs.ext4", "-q", "-F", "-b", "4096", "-d", root, image, "4096"],
            check=True)
        image.replace(args.output)


if __name__ == "__main__":
    main()
