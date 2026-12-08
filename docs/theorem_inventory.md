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
| Footprint | `admit_frames_other_domain`、`switch_frames_other_components`、`syscallEnter_frames_other_components`、`destroy_frames_other_credit` | 准入/切换/陷入/回收框架性质 | checked |
| NonInterference | `traceNI_cons`、`traceNI_head`、`traceNI_tail` | 轨迹级非干扰 | checked |
| KernelRefine | `R_K_abstractOf`、`ksend_step_simulates`、`kdestroy_step_simulates` | 具体层前向模拟 | checked |
| Arch | `userAccess_arch_independent`、`sendGuard_arch_independent`、`control_path_arch_independent`、`context_switch_distinct_three_arch` | 架构解耦、三 ISA 上下文可区分 | checked |
| MiniC | `csend_step_simulates`、`cmap_step_simulates`、`cdestroy_step_simulates`、`cadmit_step_simulates`、`cswitch_step_simulates`、`csyscallEnter_step_simulates` 及五条拒绝对应定理 | 六条精化路径 | checked |
| MiniC | `cdestroy_reclaims`、`csend_trace_lifts`、`mixed_trace_lifts` | 回收完备性与六路轨迹提升 | checked |
| MiniC | `creceive_step_simulates`、`creceive_reject_no_successor` | 第 7 条 receive 扩展性路径（不计入六个关注点） | checked |
| Faults | `inverted_accepts_kernel_page`、`forged_owner_rejected`、`forged_admission_rejected`、`dangling_thread_switch_rejected`、`incomplete_reclaim_breaks_threadsActive`、`pact_destroy_clears_binding` | 六类公开故障形态负控 | checked |
| Explore | `stepAgreement` 有界穷举 | 3060 条轨迹差分审计（两组字母表） | checked |
| Generic | `archAxioms_of_params`、`archAxioms_decode_faithful`、`archAxioms_decoding_independent` | 架构公理接口与参数无关解码 | checked |
| Generic | `raw_user_decoding_iff_modes_distinct`、`no_collapse_with_faithful_decoding` | 模式区分性是忠实解码的必要条件 | checked |
| Pattern | `pattern_iter_lifts`、`pattern_step_simulates`、`pattern_step_rejects` | 通用精化模式与一次轨迹归纳 | checked |
| Pattern | `sendPattern`、`mapPattern`、`admitPattern`、`switchPattern`、`syscallPattern`、`destroyPattern`、`receivePattern` | 六条路径 + 第 7 条扩展性路径为模式实例 | checked |
| Pattern | `pattern_extends_to_new_path`、`reject_with_side_effect_is_not_noop`、`reject_premise_requires_noop` | 模式可扩展性（新路径无需改结构）与三项义务最小性 | checked |
| CExpr | `send_extract_sound`、`send_extract_complete`、`send_extract_iff` 及其余四条 `*_extract_iff` | C guard 抽取的双向等价 | checked |
| CExpr | `extracted_sites_count`、`destroy_extract_irrelevant` | 源码站点数据与无守卫回收 | checked |
| CExpr | `extracted_send_enables_abstract`、`extracted_map_enables_abstract`、`extracted_switch_enables_abstract` | 抽取–精化交换图：抽取真 ⇒ 抽象规则启用 | checked |
| CExpr | `tampered_send_guard_detected`、`tampered_and_correct_guards_differ` | 篡改 guard 的负控（抽取非同义反复） | checked |
| CSubset | `send_stmt_equiv`、`map_stmt_equiv`、`admit_stmt_equiv`、`switch_stmt_equiv`、`syscall_stmt_equiv`、`destroy_stmt_equiv` | C 语句与 MiniC 规则逐步等价 | checked |
| CSubset | `csubset_composition_preserves_contract`、`six_c_slices_compose` | 有限序列组合保持契约 | checked |

构建成功才可将状态标记为 `checked`。仓库不声称任何 C/汇编实现已经完成全程序精化；
C 表达式与语句子集不含指针、动态分配与并发，抽取是对建模子集的理想化。
