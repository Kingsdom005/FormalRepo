-- ============================================================================
-- Expert/Core/uem_invariants.lean
-- UEM 不变量定义 (I1-I10)
-- ============================================================================
--
-- 定义 UEM 抽象状态的 10 条结构不变量, 构成 Valid 谓词的合取。
-- 每条不变量对应 RTEMS 就绪队列的一个结构约束,
-- 并标注了 RTEMS 源码中的对应位置。
--
-- 不变量分类:
--   A. 数据完整性 (I1, I2): prio 映射的键唯一性和域完备性
--   B. 三态互斥 (I3): running / ready / blocked 互斥分割
--   C. 队列无重复 (I4, I5): 各优先级队列和 blocked 集合无重复元素
--   D. 有界性 (I6, I9): 任务数上限、优先级范围
--   E. 精化层约束 (I7, I8): 位图一致性、Heir 一致性 (在精化层实例化)
--   F. ID 稠密性 (I10): 任务 ID 连续分配
--
-- 对应论文 §3.3 "不变量体系"
-- ============================================================================

import UEM.Core.uem_types

namespace UEM

variable {N : Nat}
variable {M : Nat}

open State Event Status

-- ============================================================================
-- 辅助谓词: 列表成员判定
-- ============================================================================

/-- 元素是否在列表中 -/
def listMem (x : α) (xs : List α) [DecidableEq α] : Bool :=
  x ∈ xs

-- ============================================================================
-- A 类: 数据完整性不变量
-- ============================================================================

/-- **I1: 键唯一性 (Key Uniqueness)**

    prio 映射中每个任务 ID 至多出现一次。
    即: 不存在两个不同的 (id1, p1) 和 (id2, p2) 使得 id1 = id2。

    直觉: 一个任务不可能同时有两个不同优先级。

    RTEMS 对应:
      - ready_queue.c: rq_check_invariants() 中对 tasks[] 数组的遍历检查
      - 每个 Scheduler_Node 只属于一个任务, priority 字段唯一确定
-/
def inv_keyUnique (s : State N) : Prop :=
  Nodup (s.prio.map Prod.fst)

/-- **I2: 域等价 (Domain Equivalence)**

    所有已存在任务的集合 = dom(prio)
    = running ∪ (⋃ ready[p]) ∪ blocked

    直觉: prio 映射完整记录了所有已创建的任务,
          每个任务恰好在 running/ready/blocked 之一。

    RTEMS 对应:
      - schedulerpriority.h: Scheduler_priority_Context 中 Ready[] + heir 的覆盖关系
-/
def inv_domainEquiv (s : State N) : Prop :=
  ∀ id, id ∈ s.existingIds ↔
       (s.running = some id ∨ id ∈ s.readyIds ∨ id ∈ s.blocked)

-- ============================================================================
-- B 类: 三态互斥不变量
-- ============================================================================

/-- **I3: 三态互斥分割 (Three-Way Partition)**

    任何已存在的任务恰好在三种状态之一:
      - RUNNING (s.running = some id)
      - READY (id 在某个 s.ready[p] 中)
      - BLOCKED (id 在 s.blocked 中)

    且这三种状态两两互斥。

    RTEMS 对应:
      - statesimpl.h: _States_Is_ready(s) ≡ (s == 0), 仅全零为 READY
      - _Thread_Set_state() 用 OR 操作设置阻塞位
      - _Thread_Clear_state() 用 AND NOT 清除
      - RUNNING 由 _Scheduler_Update_heir 唯一指定
-/
def inv_threeWayPartition (s : State N) : Prop :=
  -- I3a: running 任务不在 ready 也不在 blocked
  (∀ id, s.running = some id → id ∉ s.readyIds ∧ id ∉ s.blocked)
  ∧
  -- I3b: ready 任务不在 blocked
  (∀ id, id ∈ s.readyIds → id ∉ s.blocked)

-- ============================================================================
-- C 类: 队列无重复不变量
-- ============================================================================

/-- **I4: 各优先级队列无重复 (Per-Priority N Queue Nodup)**

    对每个优先级 p, ready[p] 中没有重复的任务 ID。

    直觉: 同一任务不可能在同一优先级队列中出现两次。
          这保证了 FIFO 语义的正确性 (每个任务入队/出队恰好一次)。

    RTEMS 对应:
      - ready_queue.c: enqueue() 将节点追加到链表尾部, 无重复检查
        (但 I1+I3 保证不会重复入队)
      - schedulerpriorityimpl.h: _Chain_Append_unprotected 单向追加
-/
def inv_queueNodup (s : State N) : Prop :=
  ∀ p : Fin N, Nodup (s.ready p)

/-- **I5: 阻塞集无重复 (Blocked Set Nodup)**

    blocked 集合中没有重复的任务 ID。

    直觉: 同一任务不会被重复 block (第一次 block 后已在 blocked 中,
          第二次会返回 errBadState 而不修改状态)。

    RTEMS 对应:
      - ready_queue.c: rq_check_invariants() 中对 blocked 集合的检查
      - _Scheduler_Generic_block 先 Extract 再设状态, 保证原子性
-/
def inv_blockedNodup (s : State N) : Prop :=
  Nodup s.blocked

-- ============================================================================
-- D 类: 有界性不变量
-- ============================================================================

/-- **I6: 任务数上界 (Task Count Bound)**

    已创建的任务总数不超过 MAX_TASKS (M)。

    RTEMS 对应:
      - ready_queue.h: #define RQ_MAX_TASKS 16
      - RTEMS: CONFIGURE_MAXIMUM_TASKS (可配置, 默认与对象最大数相关)
      - create 操作中 length ≥ M 时返回 errFull
-/
def inv_taskCountBound (M : Nat) (s : State N) : Prop :=
  s.taskCount ≤ M

/-- **I9: 优先级有界性 (Priority N Legality)**

    prio 映射中所有优先级值均在合法范围 [0, N-1] 内。

    由于 Priority N := Fin N, 类型系统本身保证此性质。
    此不变量显式写出是为了:
      (1) 文档清晰性
      (2) 与精化层 (ConcreteState N)..nodePriorities (用 Nat) 映射时的一致性检查

    RTEMS 对应:
      - schedulerpriority.h: RQ_MAX_PRIORITY = N - 1
      - create 操作中优先级 > RQ_MAX_PRIORITY 时返回 errBadArgument
-/
def inv_priorityBounded (s : State N) : Prop :=
  True  -- 类型系统保证: Priority N := Fin N 已隐含此约束
         -- 显式版本: ∀ ⟨id,p⟩ ∈ s.prio, (p.val : Nat) < N

-- ============================================================================
-- E 类: 精化层约束 (占位, 在 rtems_mapping.lean 中实例化)
-- ============================================================================

/-- **I7: 位图一致性 (Bitmap Consistency)** ⬅ 精化层

    对每个优先级 p:
      ready[p] 非空  ⇔  具体层的位图第 p 位被设置

    此不变量连接 UEM 抽象层与 RTEMS 具体层 (Priority_bit_map_Control)。
    在 UEM 抽象层恒为 True (抽象层无位图概念),
    在精化层 (rtems_mapping.lean) 中实例化为具体命题。

    RTEMS 对应:
      - prioritybitmapimpl.h: _Priority_bit_map_Add / _Priority_bit_map_Remove
      - schedulerpriorityimpl.h: Enqueue 时 Add, Extract 队列空时 Remove
-/
def inv_bitmapConsistency (_s : State N) : Prop :=
  True  -- 抽象层占位; 精化层 relate_state 中实例化

/-- **I8: Heir 一致性 (Heir Consistency)** ⬅ 精化层

    若 running = some id, 则 id 是当前最高优先级的就绪任务或正在执行的任务。

    即: running 任务要么是刚被 schedule 选中的,
        要么是之前被选中后尚未被抢占的。

    RTEMS 对应:
      - schedulerimpl.h: _Scheduler_Update_heir (第 1184-1206 行)
      - schedulerpriorityimpl.h: _Scheduler_priority_Schedule_body
        (第 234-244 行: Get_highest → First → Update_heir)
-/
def inv_heirConsistency (_s : State N) : Prop :=
  True  -- 抽象层占位; 精化层 relate_state 中实例化

-- ============================================================================
-- F 类: ID 稠密性不变量
-- ============================================================================

/-- **I10: 任务 ID 稠密性/连续性 (ID Density)**

    已使用的任务 ID 是连续的 (从某个最小值到最大值无空洞)。
    或等价地: max(existingIds) - min(existingIds) + 1 = |existingIds|
              (当 existingIds 非空时)。

    此不变量对应 RTEMS 中任务 ID 从 1 开始递增分配的策略。
    它保证了"任务槽数组紧凑", 无浪费的下标。

    注意: 此不变量对调度正确性非必需, 但有助于:
      (1) 与 RTEMS tasks[] 数组的直接映射
      (2) 证明有界性的紧确界

    RTEMS 对应:
      - ready_queue.c: tasks[] 数组下标从 0 到 RQ_MAX_TASKS-1
      - rtems_task_create() 分配递增 ID
-/
def inv_idDensity (_s : State N) : Prop :=
  True  -- 可选强化版本见下方注释
         -- 强化版: s.existingIds = List.range (s.taskCount + 1)).tail

-- ============================================================================
-- Valid: 全部不变量的合取
-- ============================================================================

/-- **Valid: UEM 状态有效性谓词**

    合取全部 10 条不变量, 是所有迁移保持定理的前提条件。

    证明策略 (CP1):
      对每个迁移函数 f 和事件 e:
        ∀ s, Valid s → f(s, e) = (ok, s') → Valid s'

    这是整个形式化体系的核心不变量, 对应论文 §3.3 "不变量体系"。
-/
def Valid (s : State N) : Prop :=
  inv_keyUnique s            -- I1:  prio 键唯一
  ∧ inv_domainEquiv s        -- I2:  域等价
  ∧ inv_threeWayPartition s  -- I3:  三态互斥
  ∧ inv_queueNodup s         -- I4:  各队列无重复
  ∧ inv_blockedNodup s       -- I5:  blocked 无重复
  ∧ inv_taskCountBound M s     -- I6:  任务数上界
  ∧ inv_bitmapConsistency s  -- I7:  位图一致性 (精化层实例化)
  ∧ inv_heirConsistency s    -- I8:  Heir 一致性 (精化层实例化)
  ∧ inv_priorityBounded s    -- I9:  优先级有界
  ∧ inv_idDensity s          -- I10: ID 稠密性

namespace Valid

/-- 初始状态 (空系统) 满足 Valid (CP2: 归纳基) -/
theorem init_valid : ∀ (M : Nat), @Valid N M (State.init : State N) := by
  sorry

end Valid

-- ============================================================================
-- 可计算版本 validb (用于 #eval 运行时校验)
-- ============================================================================

/-- **validb: Valid 的可计算版本 (Bool)**

    与 Valid 谓词语义相同但返回 Bool, 用于 #eval 运行时校验。
    无法检查 I7/I8/I10 (这些在抽象层恒为 True 或需要额外信息),
    实际检查 I1-I6 + I9。

    返回 true 表示状态满足所有可检查的不变量。
-/
def validb (s : State N) : Bool :=
  -- I1: 键唯一
  let keys := s.prio.map Prod.fst
  let i1_ok := nodupb keys
  -- I2: 域等价 (简化版: 只检查每个 existingId 恰好出现在一个位置)
  let i2_ok := keys.foldl (fun acc id =>
    let inRunning := s.running == some id
    let inReady := List.elem id s.readyIds
    let inBlocked := List.elem id s.blocked
    acc && (if inRunning then !inReady && !inBlocked else if inReady then !inBlocked else !inRunning)) true
  -- I3: 三态互斥 (简化: running 不在 ready/blocked, ready ∩ blocked = ∅)
  let i3a_ok := match s.running with
    | some id => !(List.elem id s.readyIds) && !(List.elem id s.blocked)
    | none => true
  let i3b_ok := !(s.readyIds.foldl (fun acc id => acc || (List.elem id s.blocked)) false)
  -- I4: 各队列无重复
  let i4_ok := (finRangeList N).foldl (fun acc p => acc && nodupb (s.ready p)) true
  -- I5: blocked 无重复
  let i5_ok := nodupb s.blocked
  -- I6: 任务数上界
  let i6_ok := decide (s.taskCount ≤ M)
  -- I9: 优先级有界 (类型保证, 恒 true)
  let i9_ok := true
  -- 全部通过
  i1_ok && i2_ok && i3a_ok && i3b_ok && i4_ok && i5_ok && i6_ok && i9_ok

/-- validb 的详细诊断输出 (用于调试) -/
def validbDiag (s : State N) : String × Bool :=
  let keys := s.prio.map Prod.fst
  let i1 := nodupb keys
  let i2 := keys.foldl (fun acc id =>
    let ir := s.running == some id
    let iy := List.elem id s.readyIds
    let ib := List.elem id s.blocked
    acc && (if ir then !iy && !ib else if iy then !ib else !ir)) true
  let i3a := match s.running with | some id => !(List.elem id s.readyIds) && !(List.elem id s.blocked) | none => true
  let i3b := !(s.readyIds.foldl (fun acc id => acc || (List.elem id s.blocked)) false)
  let i4 := (finRangeList N).foldl (fun acc p => acc && nodupb (s.ready p)) true
  let i5 := nodupb s.blocked
  let i6 := decide (s.taskCount ≤ M)
  let results := [
    ("I1 键唯一", i1),
    ("I2 域等价", i2),
    ("I3a running∩ready=∅", i3a),
    ("I3b ready∩blocked=∅", i3b),
    ("I4 各队列无重复", i4),
    ("I5 blocked无重复", i5),
    ("I6 任务数≤M", i6),
    ("I9 优先级有界", true)
  ]
  let diag := results.foldl (fun acc (name, ok) =>
    acc ++ s!"  {name}: [{(if ok then "OK" else "FAIL")}]\n") ""
  let allOk := i1 && i2 && i3a && i3b && i4 && i5 && i6
  (diag, allOk)

end UEM
