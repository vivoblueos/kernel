# 参考工程分析：bluekernel-main-20261104（posix-issue8-phase0 快照）

性质：同一 vivo 谱系的 RV64 POSIX 平行分支，M-only，自带独立 `user/` 子系统（AddressSpace/Process/Region），
与主线 BlueKernel-rv64 的上游调度/地址空间模型不同——**可借算法与设计，不能整段搬代码**。

对照基线：主线 main @ `bc3d4e630`（#14 后）。

## 一、可直接参考的资产（按主线缺口排序）

### 1. fork（主线 L2-1，ENOSYS）—— `kernel/kernel/src/user/mod.rs:1424`
- 帧 `frame.clone()`、`a0=0`、`mscratch` 自带父进程 user sp、`mepc` 保留；
- `AddressSpace::fork_clone()` 只共享不拷贝页，父子都去 W；
- `fd_manager().fork_copy()` 复制槽位、共享 File（offset 共享，POSIX 语义）；
- 子进程经 `enter_user_from_frame(child_frame, satp)` 进 U 态。
- 主线移植时适配点：换成主线的 `arch::Context` 帧与 `Thread::Builder`，共享策略对接主线 FrameAllocator。

### 2. COW + 按需分页（主线 L3-3，全仓缺失）—— `user/mod.rs:834 fault_in()` + `trap.rs:381`
- `SHARED_FRAMES` 物理页引用计数（`share_frame/drop_frame_ref/frame_is_shared`）；
- `fault_in(va, need)` 两类 miss：未映射→分配零页映射（demand paging）；已映射但只读且为共享页→拷单页、重映射、`drop_frame_ref(old)`（COW）；
- 越出 Region / 只读段写 → 返回 false 交 SIGSEGV 路径；
- trap 12/13/15 按取指/读/写推导 `Perms`，成功后 **mepc 不推进、重执行故障指令**；
- 主线 A1 白名单臂将来必须给这条路径让路（与之前判断一致）。

### 3. mmap / munmap（主线 L3-1，`todo!()`）—— `user/mod.rs:1490/1530`
- VMA 用 `Region{start,end,perms,shared}` 链表 + `map_next` 向上增长；
- 仅 MAP_ANONYMOUS，MAP_SHARED/PRIVATE 互斥校验，文件映射/EINVAL 诚实拒绝；
- 注意：**无 brk、无文件 mmap、无 mprotect**，只够做匿名堆第一步。

### 4. 信号（主线 L3-2，全 TODO）—— `kernel/kernel/src/signal/`（delivery.rs 379 行 + posix/）
- `deliver_fault(ctx, SIGSEGV)` / `deliver_async`；`sigframe` 栈上保存 + `SIGTRAMPOLINE_VA` 跳板 + `sigreturn` 恢复；
- SIG_DFL/IGN 分组语义、SIGKILL 不可捕获、SIGCHLD/URG/WINCH 默认忽略；
- `sigprocmask` 已实现（posix/syscalls.rs:194）。
- 主线适配点：信号帧结构要对齐主线 Context 与栈布局。

### 5. execve argv/envp + auxv（主线 L3-4，仅 AT_PAGESZ）—— `user/mod.rs:1571` / `elf.rs`
- `uptr::cstr/cstr_vec` 取路径/参数；argc/argv/envp/auxv 栈块布局（`user/mod.rs:475`）；
- 已填 AT_PHDR/AT_ENTRY/AT_PAGESZ，PHDR 地址由 AddressSpace 保存（`:260`）。

### 6. S-mode 迁移完整方案（主线刚讨论过）—— `DEFECTS.md` DF-05 + 附录A + `tools/smode_probe/`
- Phase0 探针已实测：能进 S、ecall 路由 M、medeleg 后 stvec/sret 可用、S 态 satp 生效；
- 关键参数：`medeleg=0xB1FF`（0–8、12、13、15，不委托 cause 9）、`mideleg=0x222`、`mie=0x888`；
- MTIP 不可委托：M 态先停 mtimecmp 再 `csrs mip,STIP`；MSIP 清后 `csrs mip,SSIP`；
- 改动面表 A：trap 宏切 sscratch/scause/stval/sepc/sret，Context 三字段改名（约22处引用），`previous_privilege()` 读 SPP，enter_user 改 SPP=U+sret；
- 三个实测坑：S 态自映射 PTE 必须 U=0；satp.PPN(bits43:0) 与 PTE.PPN(bits53:10) 差 <<10；M handler 与 S 不能共用栈。

### 7. SBI 层骨架 —— `arch/riscv/sbi.rs`（967 行）
- SbiCall encode/decode、dispatch、firmware_entry；TIME(set_timer)/IPI/HSM/SRST/DBCN EID；send_ipi/clear_ipi/putchar。

### 8. 其他可借
- `sys_waitpid` 退出状态字 WEXITSTATUS 8..16 移位（`user/mod.rs:1606`）；
- `vfs/uptr.rs` bounce buffer + EFAULT 校验；
- DF-15 的 SMP 坑记录：`current_cpu_id()` 必须读 mhartid（读 tp 会被清零）、跨核槽位每线程化——主线 SMP 硬化可对照。

## 二、它也没有的（别抱期望）
- brk；文件 mmap / MAP_SHARED / msync / mlock；dlopen/dlsym/PT_INTERP 动态链接；
- TLS：内核不写 tp，仅 librs 侧有 `librs/src/tls.rs` 未接；
- 本身仍 M-only，S 态只有探针与计划；aarch64 EL0 直接 panic；
- mmap 仅匿名，POSIX 用例本体当时还在 M 态跑（DF-17）。

## 三、使用建议
按主线顺序取用：**fork 设计（第1条）→ COW/fault_in（第2条）与 mmap VMA（第3条）合并做地址空间扩充 → 信号（第4条）→ auxv（第5条）**。S-mode（第6/7条）在主线进入该里程碑时再翻 DEFECTS 附录A，参数与三坑可直接省掉一次实测。
读代码时只取数据结构与状态机，帧/调度/分配器一律重写成主线 BlueKernel 的类型。
