## 产品概述

基于 RTEMS 微内核原型系统（`rtems-rtp_user_lyq_0606`）的确定性优先级调度器（DPS, Deterministic Priority Scheduler），使用 Lean 4 和 UEM（统一执行模型）方法论，在 `Expert/` 目录下构建**完整的大论文形式化验证体系**。该体系将 RTEMS 调度器源码（`cpukit/score/src/schedulerpriority*.c` 及 `schedulerimpl.h`）逐行映射到 UEM 抽象模型，机器可检查地证明 **8 大类 40+ 条性质**，涵盖结构不变量、状态机良构性、调度正确性、安全性、活性、精化前向仿真、RTEMS 特有语义、组合归纳性，并提供可执行的运行时校验与论文级文档。

## 核心功能

### A. 结构不变量体系（I1-I10，10 条）

- I1: `prio` 映射键唯一（无重复任务 ID）
- I2: 现存任务集合 = `dom(prio)`（域等价完备性）
- I3: running / ready / blocked 三态互斥分割（每个任务恰属其一）
- I4: 每个优先级队列内部无重复（FIFO 完备性）
- I5: blocked 集合无重复
- I6: 任务总数不超过 MAX_TASKS（16，对应 RTEMS CONFIGURE_MAXIMUM_TASKS）
- I7: 位图一致性——非空 ready[p] 当且仅当位图第 p 位被设置（连接 UEM 抽象与 RTEMS 具体层）
- I8: Heir 一致性——running 任务即为 heir（对应 `_Thread_Heir` 与 executing 一致）
- I9: 优先级有界性——所有优先级值 ∈ [0, MAX_PRIORITY]（RTEMS 为 [0,255]，demo 为 [0,7]）
- I10: 任务 ID 稠密性/连续性——ID 从 1 开始连续分配（对应 create 的 ID 生成策略）

### B. 状态机性质（SM1-SM5，5 条）

- SM1: 良构性——每步迁移只改变有限个字段（不会产生"幽灵"副作用）
- SM2: 确定性——给定合法状态和事件，后继状态唯一（UEM 是确定性的 CSEM）
- SM3: 完备性——对 Valid 状态，每个事件都有定义（不会出现未处理的 bottom）
- SM4: 错误操作幂等性——对同一状态重复执行同一错误操作，结果不变
- SM5: 状态转换合法性——每次状态变化遵守 RTEMS 状态转换图（DORMANT→READY→RUNNING→BLOCKED→READY，不允许非法跳转）

### C. 调度正确性（SC1-SC8，8 条）

- SC1: 最高优先级选中——schedule 选中的任务属于最高非空优先级（对应 `_Priority_bit_map_Get_highest` 的正确性）
- SC2: 同优先级 FIFO——同优先级内按到达顺序服务（队头先出，对应 `_Chain_First` 取的是最早入队的）
- SC3: 抢占正确性——高优先级任务 unblock 后若其优先级 < 当前 heir 优先级则触发 heir 更新（对应 schedulerpriorityunblock.c 第 70-72 行的抢占判断）
- SC4: Yield 重排不变性——yield 不改变 running 但将当前任务移到同优先级队尾（FIFO 重排语义）
- SC5: Update_priority 迁移正确性——动态变更优先级时任务从旧优先级队列迁移到新优先级队列（对应 `_Scheduler_priority_Ready_queue_update`）
- SC6: 调度决策单调性——向就绪队列添加任务不会降低下次 schedule 选中任务的优先级
- SC7: Schedule 前置条件——schedule 将原 running 放回就绪后才选新 heir（原子性保证：不放回就不选新）
- SC8: Block 原子性——block 同时完成"从就绪移除"+"设为 blocked"+"触发重调度"三步（对应 `_Scheduler_Generic_block` 分解律）

### D. 安全性属性（SF1-SF6，6 条）

- SF1: Running 唯一性——任意时刻至多一个任务处于 RUNNING 态（单处理器假设）
- SF2: 三态分割完备性——每个现存任务恰处于 READY/RUNNING/BLOCKED 之一（无遗漏、无重叠）
- SF3: 有界性——|ready| + |blocked| + (if running then 1 else 0) = 总任务数 ≤ MAX_TASKS
- SF4: 错误操作无副作用——返回非 OK 状态码时，状态完全不变（差分检验的核心前提）
- SF5: 优先级合法性——prio 映射的所有值均在合法范围 [0, MAX_PRIORITY]
- SF6: ID 存在性——只有存在于 prio 中的任务才能出现在 running/ready/blocked 中（无"幽灵"任务）

### E. 活性属性（LV1-LV4，4 条）

- LV1: 调度可达性——存在非空就绪队列时 schedule 必成功（返回 .ok 且选中某任务）
- LV2: 非阻塞性——任何处于 BLOCKED 态的任务均可通过对应的 unblock 回到 READY 态
- LV3: 无死锁性——调度子系统自身不会死锁（不存在"所有任务都阻塞且无法唤醒"的不可恢复态，除非初始即如此）
- LV4: 弱公平性——有限次 schedule 操作后，每个就绪任务都会被选中（同优先级 FIFO 保证）

### F. 精化与前向仿真（R1-R11，11 条）

- R1: 抽象关系良构性——relate_state 对合法的具体/抽象状态对有定义
- R2: Heir 投影——concrete.heir = abstract.running（具体→抽象投影）
- R3: 链表列表投影——concrete.Ready[p] 链表遍历序列 = abstract.ready[p] 列表
- R4: 位图-就绪对应——concrete.Bit_map 非空位集合 = {p | abstract.ready[p] ≠ []}
- R5: Node 优先级一致——concrete node priority = abstract.prio 中对应值
- R6: Schedule 前向仿真——给定 relate_state(c,u) + c 执行 Schedule_body → ∃u'. u 执行 schedule ∧ relate_state(c',u')
- R7: Block 前向仿真——给定 relate_state(c,u) + c 执行 Generic_block → ∃u'. u 执行 block ∧ relate_state(c',u')
- R8: Unblock 前向仿真——给定 relate_state(c,u) + c 执行 Unblock → ∃u'. u 执行 unblock ∧ relate_state(c',u')
- R9: Yield 前向仿真——给定 relate_state(c,u) + c 执行 Yield → ∃u'. u 执行 yield_op ∧ relate_state(c',u')
- R10: Update_priority 前向仿真——给定 relate_state(c,u) + c 执行 Update_priority → ∃u'. u 执行 update_priority ∧ relate_state(c',u')
- R11: Create 前向仿真——给定 relate_state(c,u) + c 执行 Node_initialize+Enqueue → ∃u'. u 执行 create ∧ relate_state(c',u')

### G. RTEMS 特有语义（RT1-RT6，6 条）

- RT1: Generic_block 分解律——_Scheduler_Generic_block(extract, schedule) ≡ extract; if executing|heir then schedule(true)（schedulerimpl.h 第 727-750 行的形式化）
- RT2: Update_heir 语义精确性——Update_heir(new, force) 改变 heir 当且仅当 (new ≠ old ∧ (preemptible ∨ force))（schedulerimpl.h 第 1184-1206 行）
- RT3: 临界区原子性抽象——Scheduler_Acquire/Release_critical 包裹的操作在 UEM 层是原子的（单步迁移）
- RT4: 优先级映射双射保持——Map_priority ∘ Unmap_priority = id（schedulerimpl.h 第 453-475 行）
- RT5: Unblock 抢占条件——Unblock 后更新 heir 当且仅当 new_priority < heir_priority（schedulerpriorityunblock.c 第 70 行）
- RT6: Enqueue-FIFO 对应——_Chain_Append_unprotected 在 UEM 层对应 List.append（尾部追加保序）

### H. 组合与归纳性质（CP1-CP5，5 条）

- CP1: 不变量归纳性——∀ s:Valid s. ∀ e:Step(s)=s'. ⇒ Valid s'（每步保持不变量）
- CP2: 初始状态满足不变量——Valid initState（归纳基）
- CP3: 可达状态满足不变量——∀ s.reachable(initState,s) ⇒ Valid s（由 CP1+CP2 归纳得）
- CP4: 轨迹等价性——两条轨迹产生相同的状态序列当且仅当它们的事件序列相同（确定性保证）
- CP5: 传递闭包保持——若 R(c,u) 且 u → *u'（多步）且每步有前向仿真，则 ∃c'. c →* c' ∧ R(c',u')

## 边界与约束

- **环境限制**：本机 Windows 无 Lean 工具链（conda 无 lean/elan 包，GitHub 二进制下载被拦截），代码需在有 Lean 4 的环境编译验证
- **零外部依赖**：不依赖 Mathlib，所有代码自包含（仅用 Lean 4 标准库 Init/Prelude/List/Option/Fin/Nat），确保可移植
- **参数化设计**：优先级数 N 参数化（默认 N=256 对应 RTEMS，特化 N=8 对应 demo），MAX_TASKS 参数化（默认 16）
- **双轨制**：每个迁移同时提供可计算版本（def，用于 #eval）和命题版本（Inductive/定理，用于证明）
- **论文课题**：基于 RTEMS 微内核的嵌入式轻量级进程多架构适配的研究与实现
- **与 axiom 关系**：本工作是 `axiom/src/uem/` 通用 OS 框架在**调度子系统**上的精化实例；axiom 框架含地址空间/MMU/系统调用等更大范围，本工作聚焦调度器的深度形式化

## Tech Stack

- **形式化工具**: Lean 4（目标 v4.x，elan 管理，lake 构建）
- **参考实现**: 
- C 层：RTEMS DPS 调度器源码（`rtems-rtp_user_lyq_0606/cpukit/score/src/schedulerpriority*.c` + `schedulerpriorityimpl.h` + `schedulerimpl.h`）
- Python 层：`ready_queue_demo/model_check.py` 的 Model 类（UEM 参考语义）
- 已有 Lean：`ready_queue_demo/uem.lean`（391 行基础版本，提取核心逻辑并大幅扩展）
- **构建工具**: Lake（Lean 项目管理，`lakefile.lean`）
- **文档格式**: Markdown（中文，论文第三章素材 + 定理清单 + 源码映射表）

## Tech Architecture

### 三层架构 + 性质分类矩阵

```
======================================================================
  Expert/ 形式化验证体系 —— 基于 RTEMS DPS 的 UEM 完整验证
======================================================================

  Layer 3: 论文文档 & 运行时校验
  ├── docs/thesis_formalization.md      -- 论文第三章素材
  ├── docs/rtems_mapping_detail.md      -- RTEMS 源码 -> UEM 逐行映射
  ├── docs/theorem_checklist.md         -- 45+ 条定理完整清单
  └── src/uem_eval.lean                 -- #eval 运行时校验(20步轨迹)
          │
          │ 验证(CP1-CP3): #eval 轨迹逐步检查 validb
          │
  Layer 2: UEM 抽象层 + 定理证明 (45+ theorems)
  ├── src/Core/uem_types.lean           -- 类型定义(State/Event/Status/Priority)
  ├── src/Core/uem_invariants.lean      -- 不变量 I1-I10 定义(Valid 谓词)
  ├── src/Core/uem_events.lean          -- Event 归纳类型 + 辅助函数
  ├── src/Transitions/uem_transitions.lean  -- 6 个可计算迁移函数
  └── src/Proofs/uem_theorems.lean      -- 45+ 机器可检查定理:
        ├── 出错不变 × 6 (SF4 推论)
        ├── 成功保持 Valid × 6 (CP1 实例)
        ├── 调度正确性 SC1-SC8
        ├── 安全性 SF1-SF6
        ├── 活性 LV1-LV4
        ├── 状态机 SM1-SM5
        └── 前向仿真命题定义
          │
          │ 精化关系 R (Layer 2 <-> Layer 1)
          │
  Layer 1: RTEMS 具体层 + 精化证明 (11 条精化定理)
  ├── src/Refinement/rtems_types.lean       -- 具体数据结构(Bitmap/Chain/Node)
  ├── src/Refinement/rtems_mapping.lean     -- 抽象关系 R 定义(R1-R5)
  └── src/Refinement/rtems_refinement.lean  -- 精化定理 R6-R11 + RTEMS 特有 RT1-RT6
          │
          │ 对应 RTEMS 源码:
          │ schedulerpriority.h/.c   -- 数据结构定义
          │ schedulerpriorityimpl.h  -- 内联操作实现
          │ schedulerpriority{schedule,block,unblock}.c  -- 入口函数
          │ schedulerimpl.h           -- Generic_block/Update_heir/Yield
          │ prioritybitmap.h/.h       -- O(1) 位图查找
```

### 性质依赖关系图（证明顺序）

```mermaid
graph TD
    I1[I1-I10: 不变量定义] --> CP2[CP2: 初始状态有效]
    I1 --> SM3[SM3: 完备性]
    I1 --> SF6[SF6: ID 存在性]

    SM2[SM2: 确定性] --> CP4[CP4: 轨迹等价]
    SM5[SM5: 状态转换合法] --> SF4[SF4: 错误无副作用]

    SC1[SC1: 最高优先级选中] --> SC3[SC3: 抢占正确性]
    SC2[SC2: 同优先级 FIFO] --> LV4[LV4: 弱公平性]
    SC7[SC7: Schedule 原子性] --> SC8[SC8: Block 原子性]

    SF1[SF1: Running 唯一] --> SF2[SF2: 三态分割]
    SF4 --> SM4[SM4: 幂等性]

    R2[R2: Heir 投影] --> R6[R6: Schedule 仿真]
    R3[R3: 链表投影] --> R6
    R4[R4: 位图对应] --> R6
    R6 --> R7[R7: Block 仿真]
    R6 --> R8[R8: Unblock 仿真]
    R6 --> R9[R9: Yield 仿真]
    R6 --> R10[R10: Update_pri 仿真]
    R6 --> R11[R11: Create 仿真]

    RT1[RT1: Generic_block 分解] --> R7
    RT2[RT2: Update_heir 语义] --> R6
    RT5[RT5: Unblock 抢占条件] --> R8

    CP1[CP1: 不变量归纳性] --> CP3[CP3: 可达状态有效]
    CP2 --> CP3
    CP1 --> CP5[CP5: 传递闭包保持]
    R6 --> CP5
```

## Implementation Notes

### 关键设计决策

**1. 参数化优先级数 N 与 MAX_TASKS M**

```
variable {N : Nat} [NPos : Fact (0 < N)]     -- 优先级级数 (RTEMS: 256, demo: 8)
variable {M : Nat} [MPos : Fact (0 < M)]     -- 最大任务数 (RTEMS 可配, demo: 16)
def Priority := Fin N                          -- 0 = 最高优先级
def TaskId := Nat                              -- 自然数任务 ID
```

提供两个实例化：

- `Instance_Demo : N := 8, M := 16`（与 model_check.py / ready_queue.c 对齐）
- `Instance_RTEMS : N := 256, M := 256`（与实际 RTEMS 对齐）

**2. 双轨迁移系统**

```
-- 可计算版（用于 #eval 运行时校验）
def step : State → Event → Status × State

-- 命题版（用于定理证明，归纳谓词）
inductive Step : State → Event → State → Prop
  | step_create : ...  -- 每种事件的构造子，含完整前置/后置条件
  | step_schedule : ...
  | step_block : ...
  | step_unblock : ...
  | step_yield : ...
  | step_update_priority : ...
```

两者语义等价：`Step s e s' ↔ step s e = (ok, s')` 作为元定理。

**3. 具体层数据结构（精化目标）**

```
structure BitmapState where
  major : UInt16              -- 16 位 major bitmap (每组 16 个优先级)
  minors : Array 16 UInt16    -- 16 个 minor bitmap (每位一个优先级)

structure ChainState where
  nodes : List Nat            -- 链表节点 ID 序列（侵入式链表的遍历顺序）

structure ConcreteState where
  bitmap : BitmapState                    -- Priority_bit_map_Control
  chains : Array (Fin N) ChainState       -- Ready[] 链表数组
  heir : Option TaskId                    -- _Thread_Heir
  executing : Option TaskId               -- 当前执行线程
  nodePriorities : List (TaskId × Nat)    -- 每个 Scheduler_Node 的优先级
```

**4. 抽象关系 R（relate_state）**

```
def relate_state (c : ConcreteState) (u : UEM.State) : Prop :=
  (∀ p, chainToList c.chains[p] = u.ready p)         -- R3: 链表=列表
  ∧ (bitmapNonEmptySet c.bitmap = nonEmptyPriorities u)  -- R4: 位图=非空集
  ∧ c.heir = u.running                                   -- R2: Heir=running
  ∧ (∀ id, nodePriority c id = prioOf u id)             -- R5: 优先级一致
```

**5. 证明策略模式**

- **不变量保持**：对每种迁移，`simp [transition_def, Valid]` 后按不变量逐一 `constructor; simp; assumption`
- **出错不变**：`cases status <;> contradiction <|> rfl`（穷举返回码，OK 分支矛盾，其余 rfl）
- **前向仿真**：`exists; constructor <;> simp [relate_state, transition_def]`（构造存在量词后逐场合同等）
- **调度正确性**：依赖 `findHighest_mem` 引理（已证），结合 `List.head?` 和 `List.filterMap` 性质

**6. 与 axiom/src/uem/ 的关系**

- 本工作**不直接复用** axiom 代码（axiom 面向通用 OS，类型完全不兼容）
- 但**借鉴**其证明模式：归纳谓词 Transition、reachable 谓词、forward_simulation 命题形态
- 本工作的 refinement.lean 在结构上对标 axiom 的 refinement.lean，但针对调度器特化

**7. Blast Radius 控制**

- 仅在 `Expert/` 目录新建文件，零修改现有代码
- 所有文件中文注释，遵循用户编码规范（4 空格缩进、100 字符行宽、双引号）
- 每个文件可独立编译（lake 构建增量编译）

## Directory Structure

```
c:/Users/liyanqi/Desktop/formal/Expert/
├── lakefile.lean                       # [NEW] Lake 构建配置
├── lean-toolchain                      # [NEW] Lean 版本锁定 (leanprover/lean4:v4.3.0)
├── README.md                           # [NEW] 项目说明 (中文)
│
├── src/
│   ├── UEM.lean                        # [NEW] 主入口: 导入全部模块, #check 所有定理, 汇总统计
│   │
│   ├── Core/                           # ===== 核心 UEM 抽象层 =====
│   │   ├── uem_types.lean              # [NEW] 类型定义 (~120 行)
│   │   │   # TaskId, Priority(N), Status(6种), State(running/ready/blocked/prio)
│   │   │   # Event 归纳类型(6种): Create/Schedule/Block/Unblock/Yield/UpdatePriority
│   │   │   # 返回码 toNat/toStatus 转换
│   │   │   # Instance_Demo(N=8,M=16) / Instance_RTEMS(N=256,M=256)
│   │   │
│   │   ├── uem_invariants.lean         # [NEW] 不变量 I1-I10 定义 (~150 行)
│   │   │   # Valid : State → Prop (I1-I10 合取)
│   │   │   # 每条不变量独立定义 + Valid 合取
│   │   │   # 每条附 RTEMS 源码出处注释 (如 I3 → rq_check_invariants 第X行)
│   │   │   # validb : State → Bool (可计算版, 供 #eval 使用)
│   │   │
│   │   └── uem_events.lean             # [NEW] 事件辅助函数 (~80 行)
│   │       # applyEvent : State → Event → Status × State (可计算分发器)
│   │       # eventToString : Event → String (用于 #eval 打印)
│   │       # generateTrace : seed → steps → List Event (随机轨迹生成)
│   │
│   ├── Transitions/                    # ===== 迁移函数 =====
│   │   └── uem_transitions.lean        # [NEW] 6 个可计算迁移 (~200 行)
│   │       # create : State → Id → Prio → Status × State
│   │       # findHighest : State → Option (Prio × TaskId)  -- O(N) 扫描
│   │       # schedule : State → Status × Option TaskId × State
│   │       # block : State → Status × State
│   │       # unblock : State → Id → Status × State
│   │       # yield_op : State → Status × State
│   │       # update_priority : State → Id → Prio → Status × State
│   │       # 每个函数语义对齐 model_check.py + schedulerpriorityimpl.h
│   │       # 附详细注释标注 RTEMS 源码对应位置
│   │
│   ├── Proofs/                        # ===== 定理证明 (45+ 条) =====
│   │   └── uem_theorems.lean           # [NEW] 机器可检查定理 (~600 行)
│   │       # === 出错不变 (6 条) ===
│   │       # create_noop_on_err, schedule_noop_on_err, block_noop_on_err,
│   │       # unblock_noop_on_err, yield_noop_on_err, update_pri_noop_on_err
│   │       #
│   │       # === 成功保持 Valid (6 条) ===
│   │       # create_ok_preserves, schedule_ok_preserves, block_ok_preserves,
│   │       # unblock_ok_preserves, yield_ok_preserves, update_pri_ok_preserves
│   │       #
│   │       # === 调度正确性 SC1-SC8 (8 条) ===
│   │       # findHighest_mem, schedule_selects_highest_prio,
│   │       # schedule_fifo_ordering, unblock_preemption_correct,
│   │       # yield_preserves_running_reorders_fifo,
│   │       # update_priority_migrates_queue,
│   │       # schedule_monotonicity, schedule_atomic_putback_first
│   │       # block_atomic_extract_reschedule
│   │       #
│   │       # === 安全性 SF1-SF6 (6 条) ===
│   │       # running_at_most_one, three_way_partition_exhaustive,
│   │       # bounded_total_tasks, error_operations_idempotent,
│   │       # priorities_legal, no_ghost_tasks
│   │       #
│   │       # === 状态机 SM1-SM5 (5 条) ===
│   │       # well_formed_finite_change, deterministic_transition,
│   │       # total_event_handling, error_idempotence,
│   │       # state_transition_legality
│   │       #
│   │       # === 活性 LV1-LV4 (4 条) ===
│   │       # schedule_reachability, unblock_liveness,
│   │       # no_deadlock_scheduling_subsystem, weak_fairness_fifo
│   │       #
│   │       # === 组合 CP1, CP3-CP5 (4 条) ===
│   │       # invariant_induction, reachable_states_valid,
│   │       # trace_equivalence, transitive_closure_preserves
│   │       # (CP2 = Valid initState, 直接 check)
│   │       #
│   │       # === 前向仿真命题定义 ===
│   │       # forward_simulation : 定义 ∀ c u e, R(c,u) ∧ concrete_step c e = some c'
│   │       #                               → ∃ u', step u e = (ok,u') ∧ R(c',u')
│   │
│   ├── Refinement/                    # ===== RTEMS 具体层 + 精化 =====
│   │   ├── rtems_types.lean            # [NEW] 具体数据结构 (~130 行)
│   │       # BitmapState(major + minors[16]), ChainState(nodes: List Nat)
│   │       # ConcreteState(bitmap + chains + heir + executing + nodePrios)
│   │       # bitmapAdd / bitmapRemove / bitmapGetHighest (位图操作)
│   │       # chainAppend / chainExtract / chainFirst (链表操作)
│   │       # concrete_step : ConcreteState → RTEMSOp → Option ConcreteState
│   │       #
│   │   ├── rtems_mapping.lean          # [NEW] 抽象关系 R 定义 (~100 行)
│   │       # relate_state : ConcreteState → UEM.State → Prop (R1-R5 细分)
│   │       # chainToList : ChainState → List Nat (链表投影)
│   │       # bitmapNonEmptySet : BitmapState → Set (Fin N) (位图投影)
│   │       # well_formed_concrete : ConcreteState → Prop (具体层不变量)
│   │       # relate_state_well_formed : 良构性定理
│   │       #
│   │   └── rtems_refinement.lean       # [NEW] 精化定理 + RTEMS 特有性质 (~400 行)
│   │       # === 精化定理 R6-R11 (6 条) ===
│   │       # schedule_refinement, block_refinement, unblock_refinement,
│   │       # yield_refinement, update_priority_refinement, create_refinement
│   │       #
│   │       # === RTEMS 特有 RT1-RT6 (6 条) ===
│   │       # generic_block_decomposition, update_heir_semantics,
│   │       # critical_section_atomicity, priority_map_bijection,
│   │       # unblock_preemption_condition, enqueue_fifo_correspondence
│   │
│   └── Evaluation/                    # ===== 运行时校验 =====
│       └── uem_eval.lean              # [NEW] #eval 校验 (~150 行)
│           # validb : State → Bool (可计算不变量检查)
│           # runStep : State → Event → State (单步执行)
│           # runTrace : State → List Event → Bool (全轨迹执行+检查)
│           # demoEvents : List Event (20 步示例, 覆盖全部 6 种事件)
│           # complexEvents : List Event (50 步压力测试, 含边界条件)
│           # #eval "UEM 不变量运行时校验: PASS/FAIL"
│           # #eval "压力测试: PASS/FAIL"
│
└── docs/
    ├── thesis_formalization.md        # [NEW] 论文第三章素材 (~500 行 Markdown)
    │   # 3.1 形式化方法概述 (UEM/CSEM/差分检验/精化)
    │   # 3.2 UEM 抽象模型定义 (类型/不变量/迁移)
    │   # 3.3 不变量体系 (I1-I10 陈述与直觉解释)
    │   # 3.4 正确性证明 (调度/安全/活性/状态机, 各选 2-3 条代表定理)
    │   # 3.5 精化关系 (R 定义 + 前向仿真 + RTEMS 映射)
    │   # 3.6 验证结果 (#eval 通过 + 定理统计)
    │
    ├── rtems_mapping_detail.md        # [NEW] RTEMS 源码逐行映射表 (~400 行)
    │   # 每个 RTEMS 函数 → UEM 迁移 → Lean 定理 三列对照
    │   # schedulerpriorityimpl.h 每个内联函数的映射
    │   # schedulerimpl.h Generic_block/Update_heir 的分解映射
    │   # prioritybitmap.h 位图操作的抽象映射
    │   # 数据结构字段对照表 (C struct ↔ Lean structure)
    │
    └── theorem_checklist.md           # [NEW] 定理完整清单 (~300 行)
        # 编号 | 类别 | 定理名 | 陈述摘要 | 证明状态 | 对应 RTEMS 源码
        # 共 45+ 条, 含已证/待证/sorry 标记
```

## Key Code Structures

### UEM.State（核心抽象状态，所有性质的载体）

```
structure UEM.State : Type where
  running : Option TaskId                          -- SF1: 至多 one
  ready   : Fin N → List TaskId                     -- 按优先级分组的 FIFO 队列
  blocked : List TaskId                             -- 阻塞任务集合
  prio    : List (TaskId × Fin N)                   -- 任务→优先级映射 (键唯一: I1)
```

### Valid 不变量（I1-I10 合取，CP1/CP3 的核心）

```
def Valid (s : UEM.State) : Prop :=
  List.Nodup (s.prio.map ·.1)                        -- I1: 键唯一
  ∧ (∀ id, id ∈ existingIds s ↔ id ∈ domPrio s)    -- I2: 域等价
  ∧ (∀ id, id ∈ runningId s → id ∉ readyIds s ∧ id ∉ s.blocked)  -- I3a
  ∧ (∀ id, id ∈ readyIds s → id ∉ s.blocked)                  -- I3b
  ∧ (∀ p, List.Nodup (s.ready p))                         -- I4: 各队列无重复
  ∧ List.Nodup s.blocked                                    -- I5: blocked 无重复
  ∧ s.prio.length ≤ M                                       -- I6: 上界
  ∧ True                                                    -- I7: 占位(精化层实例化)
  ∧ True                                                    -- I8: 占位(精化层实例化)
  ∧ (∀ ⟨id,p⟩ ∈ s.prio, (p.val : Nat) < N)                  -- I9: 优先级有界
  ∧ True                                                    -- I10: 占位(需扩展 State)
```

### 前向仿真命题（R6-R11 的统一形态）

```
def forward_simulation (e : Event) : Prop :=
  ∀ (c : ConcreteState) (u : UEM.State),
    relate_state c u →
    match concrete_step c e with
    | some c' => ∃ u', step u e = (.ok, u') ∧ relate_state c' u'
    | none => True   -- 具体侧未执行, 无义务
```

## Agent Extensions

### SubAgent

- **code-explorer**
- Purpose: 深度探索 RTEMS 调度器源码目录结构和关键实现细节（已完成两轮：RTEMS 完整语义 + axiom UEM 性质体系），确认调度器 API、数据结构、状态转换规则、并发安全机制的精确代码位置
- Expected outcome: 获得 RTEMS DPS 调度器的完整调用链、数据流、25+ 种线程状态转换规则、Generic_block 分解语义、Update_heir 抢占条件——用于建立精确的源码到 UEM 的逐行映射表（写入 `docs/rtems_mapping_detail.md`）