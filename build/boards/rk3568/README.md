# Boot RK3568 with an ext4 root filesystem in RAM

The optional `initrd-ext4.conf` overlay mounts a raw ext4 image as `/` on
`ram0`. The kernel reads and writes the bootloader's buffer directly. Writes
last until reboot. The default configuration still uses tmpfs.

## Build a shell image

From the repository root with the normal build environment set up, run

```sh
gn gen out/ram-rk --args='board="rk3568" build_type="debug" defconfig_files="../../kernel/kconfig/config/rk3568/debug/defconfig,../../kernel/kconfig/config/initrd-ext4.conf"'
ninja -C out/ram-rk shell
```

Use `out/ram-rk/bin/shell.bin` as the arm64 Image. This target includes the
kernel shell. Mounting the filesystem does not launch a userspace init process.

Create a sample 16 MiB image with e2fsprogs in a fresh output directory.

```sh
mkdir -p out/fixture
echo 'booted from initrd!' > out/fixture/hello.txt
mkfs.ext4 -q -F -b 4096 -d out/fixture out/rootfs.ext4 4096
```

An existing image must be an uncompressed ext4 filesystem with no partition
table. The length must be a nonzero multiple of 512 bytes.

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

## Reproduce on QEMU AArch64

Use the same `out/rootfs.ext4`. QEMU loads this raw Image at `0x40080000`,
so override the default ELF link address for this build.

```sh
printf '%s\n' CONFIG_KERNEL_PHYS_BASE=0x40080000 > out/boot-image.conf
gn gen out/ram-qemu --args='board="qemu_virt64_aarch64" build_type="debug" defconfig_files="../../kernel/kconfig/config/qemu_virt64_aarch64/debug/defconfig,../../kernel/kconfig/config/initrd-ext4.conf,../../out/boot-image.conf"'
ninja -C out/ram-qemu shell
qemu-system-aarch64 -accel tcg -M virt,virtualization=on,gic-version=3 \
  -cpu cortex-a53 -smp 8 -m 128M -nographic -monitor none \
  -global virtio-mmio.force-legacy=false \
  -device virtio-rng-device,bus=virtio-mmio-bus.1 \
  -initrd out/rootfs.ext4 -kernel out/ram-qemu/bin/shell.bin
```

On either target, check the preloaded file and read back a new file.

```sh
cat /hello.txt
echo X > /t
cat /t
ls /proc
```

The first read should print `booted from initrd!` and the second should
print `X`. Reloading the original image discards `/t`.
