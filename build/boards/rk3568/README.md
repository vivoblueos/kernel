# Boot RK3568 and QEMU virt from the same ext4 initrd

Both arm64 boards mount the bootloader's raw ext4 image as `/` on `ram0`.
`CONFIG_RAMDISK=y` enables this root filesystem. Builds without RAMDISK
use tmpfs.
The kernel looks for `/sbin/init`, `/etc/init`, `/bin/init` and `/bin/sh`,
in that order. If none loads, the kernel logs a warning and continues with
the built-in applications. Reloading the original image discards writes.

## Build the native images

Install e2fsprogs for `mkfs.ext4`. From the repository root, run

```sh
gn gen out/ram-rk --args='board="rk3568" build_type="debug"'
ninja -C out/ram-rk default

gn gen out/ram-qemu --args='board="qemu_virt64_aarch64" build_type="debug"'
ninja -C out/ram-qemu shell_runner run_initrd_test
```

Each build produces a board-specific `bin/shell.bin` and a portable
`bin/rootfs.ext4`. The `boot_rootfs` target creates the 16 MiB image.
Its `/sbin/init` is a short native smoke test that runs `/bin/exec_app`
via `execve` and exits. The interactive shell is built into `shell.bin`.

For a custom image, supply an uncompressed ext4 filesystem with no partition
table and a nonzero length divisible by 512 bytes. The user programs and
kernel must use the same syscall ABI.

## Run on QEMU AArch64

```sh
out/ram-qemu/bin/shell_runner-qemu.sh
# Or boot the image built for RK3568
out/ram-qemu/bin/shell_runner-qemu.sh --initrd out/ram-rk/bin/rootfs.ext4
```

The runner passes the raw arm64 Image at `0x40080000` and uses `-initrd`.
No disk is required. The boot test checks that the kernel starts
`/sbin/init`, replaces it with `/bin/exec_app` and retires the user thread.
For FATFS tests, a separate virtio disk is mounted at `/fat`. Only pass
a dedicated FAT image to `--block-img` because FATFS can format a disk it
cannot mount.

## Load with U-Boot

Copy `shell.bin`, the board's DTB and `rootfs.ext4` to the boot medium.
This example uses MMC device 0, partition 1 and a DTB named `board.dtb`.
Check `bdinfo` and the board's environment first. The kernel must enter at
EL2 at its configured physical address, `0x00c01000` for this build. Allow
space for the full Image including BSS. Choose non-overlapping addresses for
the DTB and ramdisk, including any U-Boot relocations. Keep both inside RAM
reported by the DTB and the RK3568 bootstrap window
`[0x00200000, 0xf0000000)`, outside firmware reservations.

```text
bdinfo
printenv fdt_addr_r ramdisk_addr_r
setenv kernel_addr_r 0x00c01000
load mmc 0:1 ${kernel_addr_r} shell.bin
load mmc 0:1 ${fdt_addr_r} board.dtb
load mmc 0:1 ${ramdisk_addr_r} rootfs.ext4
booti ${kernel_addr_r} ${ramdisk_addr_r}:${filesize} ${fdt_addr_r}
```

Load the filesystem last so `filesize` holds its exact byte count. Pass the
DTB in `x0` with `/chosen/linux,initrd-start` and the exclusive
`linux,initrd-end`. The kernel uses the DTB's memory banks and excludes
the reservation table, static `/reserved-memory` ranges, DTB and initrd
from page allocation. The RAM disk configuration requires both initrd bounds.

## Check the native shell

```sh
ls /sbin
echo X > /t
cat /t
ls /proc
```

Expect `init` in `/sbin` and `X` when reading back the new file.

## Linux ABI image

The QEMU `linux_app_runner` target builds `bin/linux_app.bin`, downloads and
verifies the pinned 239 MiB BusyBox filesystem, and generates a script that
passes it to QEMU with `-initrd`. The runner allocates 512 MiB so the initrd
and DTB fit above the midpoint of RAM.

```sh
gn gen out/linux-qemu --args='board="qemu_virt64_aarch64" build_type="debug" syscall_mode="linux_abi"'
ninja -C out/linux-qemu linux_app_runner
out/linux-qemu/bin/linux_app_runner-qemu.sh
```

For RK3568, use `board="rk3568"` with the same syscall mode. Build
`linux_app` to reuse the downloaded image, or `linux_abi` to fetch it too.
Use the Linux ABI kernel in the U-Boot commands above and load the matching
`gen/kernel/kernel/tests/linux_abi/linux_app_rootfs-*.ext4` as `rootfs.ext4`.

The current Linux ABI can enter the ELF interpreter for BusyBox init.
Its first `brk` call reaches the unimplemented `do_brk` handler and panics.
This path cannot yet start an interactive Linux shell.
