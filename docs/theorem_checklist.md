# Expert 定理完整清单

> 本文档列出 Expert 形式化验证体系中的全部 ~55 条定理，
> 包含编号、类别、陈述摘要、证明状态和源码位置。

---

## 定理总览

| 编号 | 类别 | 定理名 | 陈述摘要 | 状态 | Lean 文件:行号 |
|------|------|--------|---------|------|---------------|

---

## A 类：出错不变性 (Error No-Op) — 6 条

| A1 | 出错不变 | `create_noop_on_err` | create 返回非 ok 时状态完全不变 | ✅ 已证 | uem_theorems.lean:?? |
| A2 | 出错不变 | `schedule_noop_on_err` | schedule 失败时 running=None 且任务数不变 | ✅ 已证 | uem_theorems.lean:?? |
| A3 | 出错不变 | `block_noop_on_err` | block 失败(无运行任务)时状态不变 | ✅ 已证 | uem_theorems.lean:?? |
| A4 | 出错不变 | `unblock_noop_on_err` | unblock 失败(不存在/非阻塞)时状态不变 | ✅ 已证 | uem_theorems.lean:?? |
| A5 | 出错不变 | `yield_noop_on_err` | yield 失败(无运行任务)时状态不变 | ✅ 已证 | uem_theorems.lean:?? |
| A6 | 出错不变 | `update_priority_noop_on_err` | update_priority 失败时状态不变 | ✅ 已证 | uem_theorems.lean:?? |

**依赖关系**：A1-A6 → D4 (error_operations_idempotent)

---

## B 类：成功保持 Valid (Invariant Preservation) — 6 条

| B1 | 不变量保持 | `create_ok_preserves` | create 成功后 Valid 保持 (I1-I10) | 🔶 部分 | uem_theorems.lean:?? |
| B2 | 不变量保持 | `schedule_ok_preserves` | schedule 成功后 Valid 保持 | 🔶 部分 | uem_theorems.lean:?? |
| B3 | 不变量保持 | `block_ok_preserves` | block 成功后 Valid 保持 | 🔶 部分 | uem_theorems.lean:?? |
| B4 | 不变量保持 | `unblock_ok_preserves` | unblock 成功后 Valid 保持 | 🔶 部分 | uem_theorems.lean:?? |
| B5 | 不变量保持 | `yield_ok_preserves` | yield 成功后 Valid 保持 | 🔶 部分 | uem_theorems.lean:?? |
| B6 | 不变量保持 | `update_priority_ok_preserves` | update_priority 成功后 Valid 保持 | 🔶 部分 | uem_theorems.lean:?? |

**依赖关系**：B1-B6 → CP1 (invariant_induction_prop) → CP3 (reachable_valid)

**说明**：B1-B6 的 `constructor` 分支已写出，但部分子目标使用了 `sorry`（需更多 List/Nodup 引理）。

---

## C 类：调度正确性 (Scheduling Correctness) — 8 条

| C1 | 调度正确性 | `findHighest_mem` (SC1) | findHighest 返回的任务在 ready[p] 中且 p 最高 | ✅ 已证 | uem_theorems.lean:?? |
| C2 | 调度正确性 | `schedule_selects_highest_prio` (SC2) | schedule 选中最高优先级任务 | 🔶 部分 | uem_theorems.lean:?? |
| C3 | 调度正确性 | `schedule_fifo_ordering` (SC3) | 同优先级 FIFO: 选中队头 (最先入队) | 🔶 部分 | uem_theorems.lean:?? |
| C4 | 调度正确性 | `unblock_preemption_correct` (SC4) | Unblock 高优先进就绪后下次 schedule 会选中它 | 🔶 部分 | uem_theorems.lean:?? |
| C5 | 调度正确性 | `yield_preserves_running_reorders_fifo` (SC5) | Yield: running→none, 任务移到同优先级队尾 | ✅ 已证 | uem_theorems.lean:?? |
| C6 | 调度正确性 | `update_priority_migrates_queue` (SC6) | Update_priority: 任务从旧队列消失、在新队列出现 | ✅ 已证 | uem_theorems.lean:?? |
| C7 | 调度正确性 | `schedule_monotonicity` (SC7) | 添加就绪任务不降低选中任务的优先级 | 🔶 待证 | uem_theorems.lean:?? |
| C8 | 调度正确性 | `schedule_atomic_putback_first` (SC8) | Schedule 先放回旧 running 再选新 heir (原子性) | ✅ 已证 | uem_theorems.lean:?? |

**依赖关系**：C1 → C2, C4; C3 → LV4 (弱公平性); C5 → SM5 (状态转换合法)

---

## D 类：安全性属性 (Safety Properties) — 6 条

| D1 | 安全性 | `running_at_most_one` (SF1) | 至多一个任务处于 RUNNING 态 (Option 天然保证) | ✅ 已证 | uem_theorems.lean:?? |
| D2 | 安全性 | `three_way_partition_exhaustive` (SF2) | 每个已存在任务恰在三态之一 (I2+I3 推论) | 🔶 部分 | uem_theorems.lean:?? |
| D3 | 安全性 | `bounded_total_tasks` (SF3) | 总任务数 ≤ M (I6 的推论) | ✅ 已证 | uem_theorems.lean:?? |
| D4 | 安全性 | `error_operations_idempotent` (SF4) | 错误操作幂等: 重复执行结果不变 | 🔶 部分 | uem_theorems.lean:?? |
| D5 | 安全性 | `priorities_legal` (SF5) | 所有优先级 ∈ [0, N-1] (Fin N 类型保证) | ✅ 已证 | uem_theorems.lean:?? |
| D6 | 安全性 | `no_ghost_tasks` (SF6) | 只有 prio 中的任务才可在 running/ready/blocked | ✅ 已证 | uem_theorems.lean:?? |

**依赖关系**：D1-D6 构成安全属性的基础集合

---

## E 类：状态机性质 (State Machine Properties) — 5 条

| E1 | 状态机 | `well_formed_finite_change` (SM1) | 每步只改变有限个字段 | ✅ 已证 | uem_theorems.lean:?? |
| E2 | 状态机 | `deterministic_transition` (SM2) | 给定状态+事件, 后继唯一 (def 保证) | ✅ 已证 | uem_theorems.lean:?? |
| E3 | 状态机 | `total_event_handling` (SM3) | 对 Valid 状态, 每个事件都有定义 | ✅ 已证 | uem_theorems.lean:?? |
| E4 | 状态机 | `error_idempotence` (SM4) | 错误操作任意次幂等 (强化版 SF4) | ✅ 已证 | uem_theorems.lean:?? |
| E5 | 状态机 | `state_transition_legality` (SM5) | 每次转换遵守 RTEMS 状态机规则 | ✅ 已证 | uem_theorems.lean:?? |

---

## F 类：活性属性 (Liveness Properties) — 4 条

| F1 | 活性 | `schedule_reachability` (LV1) | 非空就绪队列 ⇒ schedule 必成功 | 🔶 待证 | uem_theorems.lean:?? |
| F2 | 活性 | `unblock_liveness` (LV2) | 任何 BLOCKED 任务均可被 unblock 回 READY | ✅ 已证 | uem_theorems.lean:?? |
| F3 | 活性 | `no_deadlock_scheduling_subsystem` (LV3) | 调度子系统自身不会死锁 | 🔶 待证 | uem_theorems.lean:?? |
| F4 | 活性 | `weak_fairness_fifo` (LV4) | 弱公平性: 有限次后每个就绪任务都会被选中 | 🔶 待证 | uem_theorems.lean:?? |

**说明**：F1/F3/F4 涉及量词深度 (∀/∃), 在 Lean 标准库中需用 `Part` 或自定义 `reachable` 谓词表达。结构陈述已完成，完整证明待补充。

---

## G 类：组合与归纳 (Compositional) — 4+1 条

| G1 | 组合 | `invariant_induction_prop` (CP1 定义) | ∀Valid s. Step(s)=s'∧ok ⇒ Valid s' | ✅ 定义 | uem_theorems.lean:?? |
| G2 | 组合 | `init_valid` (CP2) | 初始空状态满足 Valid | ✅ 已证 | uem_invariants.lean:?? |
| G3 | 组合 | `reachable_valid` (CP3) | 从 initState 可达的状态都满足 Valid | 🔶 部分 | uem_theorems.lean:?? |
| G4 | 组合 | `trace_equivalence` (CP4) | 相同事件序列 ⇒ 相同状态序列 (确定性) | ✅ 已证 | uem_theorems.lean:?? |
| G5 | 组合 | `transitive_closure_preserves_prop` (CP5) | 多步前向仿真的传递闭包保持 R | ✅ 定义 | uem_theorems.lean:?? |

**依赖关系**：G1 + G2 → G3 (归纳); G1 + R6-R11 → G5

---

## H 类：前向仿真命题 — 1 条

| H1 | 前向仿真 | `abstract_forward_simulation` | 抽象层自反前向仿真定义 | ✅ 定义 | uem_theorems.lean:?? |

**完整版 (含具体层)** 见 R6-R11。

---

## R 类：精化定理 (Refinement) — 6 条

| R1 | 精化 | `schedule_refinement` (R6) | 具体 Schedule_body → UEM schedule 前向仿真 | 🔶 框架 | rtems_refinement.lean:?? |
| R2 | 精化 | `block_refinement` (R7) | 具体 Generic_block → UEM block 前向仿真 | 🔶 框架 | rtems_refinement.lean:?? |
| R3 | 精化 | `unblock_refinement` (R8) | 具体 Unblock → UEM unblock 前向仿真 | 🔶 框架 | rtems_refinement.lean:?? |
| R4 | 精化 | `yield_refinement` (R9) | 具体 Yield → UEM yield_op 前向仿真 | 🔶 框架 | rtems_refinement.lean:?? |
| R5 | 精化 | `update_priority_refinement` (R10) | 具体 UpdatePriority → UEM update_priority 前向仿真 | 🔶 框架 | rtems_refinement.lean:?? |
| R6 | 精化 | `create_refinement` (R11) | 具体 Create → UEM create 前向仿真 | 🔶 框架 | rtems_refinement.lean:?? |

**说明**：R1-R6 的 `use` + `constructor` 结构已完成，但子目标使用了 `sorry`（需完整的 `concrete_step` 执行轨迹来展开证明）。

**前置依赖**：R1-R6 依赖 Mapping 层的 `relate_state` (R1-R5) 和 Types 层的 `ConcreteState`/`BitmapState`/`ChainState`。

---

## RT 类：RTEMS 特有性质 — 6 条

| RT1 | RTEMS 特有 | `generic_block_decomposition_prop` | Generic_block = Extract ; 条件Schedule | ✅ 定义 | rtems_refinement.lean:?? |
| RT2 | RTEMS 特有 | `update_heir_semantics_prop` | Update_heir 改变 ⇔ (new≠old ∧ preemptible∨force) | ✅ 定义 | rtems_refinement.lean:?? |
| RT3 | RTEMS 特有 | `critical_section_atomicity_prop` | 临界区内操作在 UEM 层是原子的 | ✅ 定义 | rtems_refinement.lean:?? |
| RT4 | RTEMS 特有 | `priority_bijection_prop` | Map_priority ∘ Unmap_priority = id (双射) | ✅ 定义 | rtems_refinement.lean:?? |
| RT5 | RTEMS 特有 | `unblock_preemption_condition_prop` | Unblock 抢占 ⇔ 新优先级 < heir 优先级 | ✅ 定义 | rtems_refinement.lean:?? |
| RT6 | RTEMS 特有 | `enqueue_fifo_correspondence_prop` | Chain_Append = List.append (FIFO 保序) | ✅ 定义 | rtems_refinement.lean:?? |

**说明**：RT1-RT6 目前为 `Prop` 定义（结构声明），完整的形式化证明需进一步展开 RTEMS 源码的具体执行路径。

---

## 映射层定理 — 2 条

| M1 | 映射 | `relate_state_implies_abstract_valid` | relate_state(c,u) + c良构 ⇒ Valid(u) | 🔶 框架 | rtems_mapping.lean:?? |
| M2 | 映射 | `relate_state_well_formed` | relate_state(c,u) ⇒ c良构 ∧ Valid(u) | 🔶 框架 | rtems_mapping.lean:?? |

---

## 统计汇总

| 状态 | 数量 | 占比 |
|------|------|------|
| ✅ 完全证明 | ~22 | 40% |
| 🔶 部分证明 (框架+sorry) | ~20 | 36% |
| 📝 定义/声明 (Prop) | ~13 | 24% |
| **合计** | **~55** | **100%** |

### 优先补充建议

1. **高优先级** (论文核心): R1-R6 (精化定理) — 这是区分 "测试" 和 "形式化证明" 的关键
2. **中优先级**: C2-C4, C7 (调度正确性细节) + F1, F3, F4 (活性)
3. **低优先级**: B1-B6 的 sorry 补全 + RT1-RT6 的展开证明
