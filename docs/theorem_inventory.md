# 机器检查定理清单

状态含义：`checked` 表示由 Lean 4.3 内核成功编译；性质编号采用 PACT 的 I1--I6。
本清单列出代表性定理，完整声明以 `src/PACT/*.lean` 为准。

| 模块 | 定理 | 对应性质 | 状态 |
|---|---|---|---|
| Core | `private_page_isolation` | I3 空间隔离 | checked |
| Core | `kernel_page_inaccessible` | I3 / 特权边界 | checked |
| Core | `budget_bounds_of_active` | I5 契约预算 | checked |
| Safety | `initial_wellFormed` | 归纳基 | checked |
| Safety | `context_thread_active` | I1、I2 | checked |
| Safety | `destroy_reclaims_threads` | I6 | checked |
| Safety | `destroy_reclaims_pages` | I6 | checked |
| Safety | `destroy_reclaims_slots` | I6 | checked |
| Safety | `destroy_establishes_reclamation` | I6 | checked |
| Safety | `syscall_entry_closes_privilege` | 特权闭合 | checked |
| Safety | `syscall_return_is_bound` | I1、I2 / 特权闭合 | checked |
| Safety | `accepted_preserves_wellFormed` | 单步保持 | checked |
| Safety | `step_preserves_wellFormed` | 成功/拒绝统一保持 | checked |
| Safety | `run_preserves_wellFormed` | 有限轨迹归纳 | checked |
| Safety | `all_reachable_states_wellFormed` | 可达状态安全 | checked |
| Footprint | `allocate_frames_other_domain` | 预算局部框架 | checked |
| Footprint | `spawn_frames_other_thread` | 线程局部框架 | checked |
| Footprint | `map_frames_other_page` | 页面局部框架 | checked |
| Footprint | `send_frames_other_slot` | 槽位局部框架 | checked |
| Footprint | `allocate_component_noninterference` | 跨组件局部非干扰 | checked |
| NonInterference | `traceNI_cons`、`traceNI_head`、`traceNI_tail` | 轨迹级非干扰 | checked |
| KernelRefine | `R_K_abstractOf`、`ksend_step_simulates`、`kdestroy_step_simulates` | 具体层前向模拟 | checked |
| Arch | `userAccess_arch_independent`、`sendGuard_arch_independent` | 架构解耦 | checked |
| MiniC | `csend_step_simulates`、`cmap_step_simulates`、`cdestroy_step_simulates` | 三条精化路径 | checked |
| MiniC | `csend_trace_lifts`、`mixed_trace_lifts` | 有限轨迹提升 | checked |
| Faults | `inverted_accepts_kernel_page`、`forged_owner_rejected` | 公开故障形态负控 | checked |
| Explore | `stepAgreement` 有界穷举 | 2801 条轨迹差分审计 | checked |

构建成功才可将状态标记为 `checked`。仓库不声称任何 C/汇编实现已经完成全程序精化。
