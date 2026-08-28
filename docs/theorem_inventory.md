# 机器检查定理清单

状态含义：`checked` 表示已由对应工具成功编译；“论文对应”使用第2章 I1--I6 编号。

| 工具 | 定理 | 论文对应 | 状态 |
|---|---|---|---|
| Lean | `private_page_isolation` | I3 空间隔离 | checked |
| Lean | `kernel_page_inaccessible` | I3/特权边界 | checked |
| Lean | `budget_bounds_of_active` | I5 契约预算 | checked |
| Lean | `initial_wellFormed` | 归纳基 | checked |
| Lean | `context_thread_active` | I1、I2 | checked |
| Lean | `destroy_reclaims_threads` | I6 | checked |
| Lean | `destroy_reclaims_pages` | I6 | checked |
| Lean | `destroy_reclaims_slots` | I6 | checked |
| Lean | `destroy_establishes_reclamation` | I6 | checked |
| Lean | `syscall_entry_closes_privilege` | 特权闭合 | checked |
| Lean | `syscall_return_is_bound` | I1、I2/特权闭合 | checked |
| Lean | `accepted_preserves_wellFormed` | 单步保持 | checked |
| Lean | `step_preserves_wellFormed` | 成功/拒绝统一保持 | checked |
| Lean | `run_preserves_wellFormed` | 有限轨迹归纳 | checked |
| Lean | `all_reachable_states_wellFormed` | 可达状态安全 | checked |
| Lean | `allocate_frames_other_domain` | 预算局部框架 | checked |
| Lean | `spawn_frames_other_thread` | 线程局部框架 | checked |
| Lean | `map_frames_other_page` | 页面局部框架 | checked |
| Lean | `send_frames_other_slot` | 槽位局部框架 | checked |
| Lean | `allocate_component_noninterference` | 跨组件局部非干扰 | checked |
| Coq | `allocate_budget_preserves` | I5 | checked |
| Coq | `release_budget_preserves` | I5 | checked |
| Coq | `private_page_isolation` | I3 | checked |
| Coq | `kernel_page_inaccessible` | I3/特权边界 | checked |
| Coq | `send_records_unique_transfer` | I4 | checked |
| Coq | `receive_delivers_only_to_receiver` | I4 | checked |
| Coq | `clear_page_reclaims` | I6 | checked |
| Coq | `clear_slot_reclaims` | I6 | checked |
| Coq | `rejected_is_noop` | 错误封闭 | checked |
| Coq | `accepted_preserves_budget_invariant` | I5 单步保持 | checked |
| Coq | `step_preserves_budget_invariant` | I5 成功/拒绝保持 | checked |
| Coq | `trace_preserves_budget_invariant` | I5 轨迹归纳 | checked |
| Coq | `allocate_other_budget_unchanged` | 预算局部框架 | checked |
| Coq | `map_other_page_unchanged` | 页面局部框架 | checked |
| Coq | `send_other_slot_unchanged` | 槽位局部框架 | checked |

构建成功才可将状态标记为 `checked`。论文中不应把这里的抽象层结论表述为 C/汇编实现
已经精化完成。
