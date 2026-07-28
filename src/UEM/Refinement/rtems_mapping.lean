-- ============================================================================
-- Expert/Refinement/rtems_mapping.lean
-- 抽象关系 R (Relate) 定义
-- ============================================================================
--
-- 定义 RTEMS 具体层 (ConcreteState N) 到 UEM 抽象层 (State N) 的
-- 抽射关系 R, 细分为 5 个子关系 (R1-R5):
--
--   R1: Heir 投影    — concrete.heir = abstract.running
--   R2: 链表投影    — concrete.chains[p] 遍历序列 = abstract.ready[p]
--   R3: 位图对应    — concrete.bitmap 非空位 = {p | abstract.ready[p] ≠ []}
--   R4: 优先级一致  — concrete.nodePriorities 映射 = abstract.prio (经 Map_priority)
--   R5: 阻塞集隐式  — abstract.blocked = {id | id ∉ ready ∧ id ≠ running}
--
-- 同时提供:
--   - chainToList: 链表→列表投影函数
--   - bitmapNonEmptySet: 位图→非空优先级集合投影
--   - well_formed_concrete: 具体层良构性谓词
--   - relate_state_well_formed: 良构性定理
--
-- 对应论文 §4.2 "抽象关系" / §4.3 "精化证明"
-- ============================================================================

import UEM.Core.uem_types
import UEM.Core.uem_invariants
import UEM.Refinement.rtems_types

namespace UEM.Refinement.Mapping

variable {N : Nat}
variable {M : Nat}

open UEM.State UEM.Event UEM.Status ConcreteState BitmapState ChainState

-- ============================================================================
-- 投影函数
-- ============================================================================

/-- **chainToList**: 将 ChainState 投影为 List TaskId。

    直觉: 模拟 RTEMS _Chain_Head_to_tail 或类似遍历,
          按 next 指针顺序收集所有节点 ID。
-/
def chainToList (c : ChainState) : List Nat :=
  c.nodes

/-- **bitmapNonEmptySet**: 从 BitmapState 提取非空优先级集合。

    返回所有 p 使得 bitmap.isSet p = true 的集合。
-/
def bitmapNonEmptySet (b : BitmapState) : List Nat :=
  (rangeList (min N 256)).filter (fun p => b.isSet p)

/-- **mapPriority**: RTEMS Map_priority 函数的 Lean 建模。

    将 unmapped priority (内部表示) 转换为 mapped priority ([0, N-1])。

    RTEMS 中: mapped = CONFIGURE_MAXIMUM_PRIORITY - unmapped (反转)
    这里简化为恒等映射 (unmapped = mapped), 因为 UEM 层已使用 [0, N-1]。
-/
def mapPriority (p : Nat) : Nat := p

/-- **unmapPriority**: mapPriority 的逆函数。 -/
def unmapPriority (p : Nat) : Nat := p

-- ============================================================================
-- 子关系定义 (R1-R5)
-- ============================================================================

/-- **R1: Heir 投影** — 具体层的 heir 等于抽象层的 running。

    直觉: RTEMS 的 _Thread_Heir 就是 UEM 的 "当前被选中运行的任务"。
    注意: RTEMS 区分 heir(继承线程) 和 executing(正在执行线程),
          在单处理器非抢占点它们通常相同; 在 UEM 层我们统一为 running。

    RTEMS 对应:
      schedulerimpl.h: _Scheduler_Update_heir 第 1184-1206 行
-/
def rel_heir (c : ConcreteState N) (u : UEM.State N) : Prop :=
  c.heir = u.running

/-- **R2: 链表投影** — 每个优先级的链表遍历序列等于抽象层的就绪列表。

    即: 对所有优先级 p, chainToList(c.chains[p]) = u.ready p

    直觉: RTEMS 用侵入式链表实现 FIFO 就绪队列,
          UEM 用纯函数式 List 表示同一概念;
          链表的遍历顺序 (head → tail) 对应 List 的元素顺序。

    RTEMS 对应:
      schedulerpriorityimpl.h: Ready[] 数组中的 Chain_Control
      _Chain_First 取队头, _Chain_Append 追加到队尾
-/
def rel_chains (c : ConcreteState N) (u : UEM.State N) : Prop :=
  ∀ p : Fin N, chainToList (c.chains p) = u.ready p

/-- **R3: 位图一致性** — 位图的非空位集合恰好对应非空就绪队列的优先级。

    即: bitmapNonEmptySet(c.bitmap) 作为集合 = {p | u.ready p ≠ []}

    直觉: RTEMS 用位图实现 O(1) 最高优先级查找,
          位图必须与实际链表状态保持同步;
          此关系保证这种同步性。

    RTEMS 对应:
      schedulerpriorityimpl.h:
        Enqueue 时调用 _Priority_bit_map_Add
        Extract 且队列为空时调用 _Priority_bit_map_Remove
      prioritybitmapimpl.h: Add/Remove 操作的实现
-/
def rel_bitmap (c : ConcreteState N) (u : UEM.State N) : Prop :=
  let bmpSet := bitmapNonEmptySet c.bitmap
  let readyNonEmpty : List Nat :=
    (finRangeList N).filterMap fun p => if (u.ready p).nonempty then some p.val else none
  -- 位图非空位集合 与 非空就绪队列优先级集合 作为集合相等
  (∀ p : Fin N, (u.ready p).nonempty ↔ p.val ∈ bmpSet)
  ∧ (∀ n : Nat, n ∈ bmpSet ↔ n ∈ readyNonEmpty)

/-- **R4: 优先级一致** — 具体层节点优先级 (经映射后) 等于抽象层 prio。

    即: 对每个任务 id, mapPriority(concrete_priority) = abstract_priority

    注意: 具体层 nodePriorities 用 Nat (可能包含 unmapped 值),
          抽象层 prio 用 Fin N (mapped 值, 已在 [0,N-1] 内),
          通过 mapPriority/unmapPriority 转换。

    RTEMS 对应:
      schedulerpriority.h: Scheduler_Node.Base.priority 字段
      schedulerimpl.h: Map_priority / Unmap_priority (第 453-475 行)
-/
def rel_priorities (c : ConcreteState N) (u : UEM.State N) : Prop :=
  (∀ id pc,
    (id, pc) ∈ c.nodePriorities →
    ∃ pu : Fin N, (id, pu) ∈ u.prio ∧ mapPriority pc = pu.val)

/-- **R5: 阻塞集隐式映射** — 抽象层的 blocked 集合是隐式推导的。

    在 RTEMS 具体层, "阻塞" 不是显式集合而是隐式状态:
      一个任务被阻塞 ⇔ 它不在任何 Ready[] 链表中且不是 heir/executing。

    UEM 抽象层将 blocked 显式化为一个集合,
      此关系保证两种表示的一致性:

    u.blocked = {id | id ∈ dom(prio) ∧ id ∉ ⋃ready[p] ∧ id ≠ running}

    RTEMS 对应:
      statesimpl.h: _States_Is_ready(s) == 0 才是 READY
      其他状态 (含各种 BLOCKED 组合) 都是非 READY
-/
def rel_blocked (c : ConcreteState N) (u : UEM.State N) : Prop :=
  -- 收集具体层中"不可见"的任务 (不在链表中也不是 heir)
  let visibleIds : List Nat :=
    (finRangeList N).bind fun p => (c.chains p).nodes
    ++ match c.heir with | some id => [id] | none => []
  -- blocked 中的任务恰好是不在 visibleIds 中但存在于 nodePriorities 中的任务
  (∀ id, id ∈ u.blocked ↔
    ((id, _) ∈ c.nodePriorities) ∧ id ∉ visibleIds)

-- ============================================================================
-- 完整抽象关系 R (R1-R5 合取)
-- ============================================================================

/-- **relate_state**: 完整的抽象关系 R = R1 ∧ R2 ∧ R3 ∧ R4 ∧ R5。

    这是精化理论的核心: 它建立了具体实现与抽象模型之间的
    "正确性桥梁"。前向仿真定理 (rtems_refinement.lean) 全部基于此关系。

    直觉: 若 relate_state c u 成立, 则具体状态 c 是抽象状态 u 的
    一个"合法的具体实现"——两者描述的是同一个调度器状态,
    只是层次不同 (c 有位图/链表细节, u 只有集合论语义)。
-/
def relate_state (c : ConcreteState N) (u : UEM.State N) : Prop :=
  rel_heir c u           -- R1: heir = running
  ∧ rel_chains c u       -- R2: 链表 = 列表
  ∧ rel_bitmap c u       -- R3: 位图 = 非空集
  ∧ rel_priorities c u   -- R4: 优先级一致
  ∧ rel_blocked c u      -- R5: 阻塞集隐式一致

-- ============================================================================
-- 具体层良构性
-- ============================================================================

/-- **well_formed_concrete**: 具体状态的良构性谓词。

    约束条件:
      1. nodePriorities 键唯一 (无重复 ID)
      2. 每个 chains[p] 中的节点都在 nodePriorities 中
      3. 不同优先级链表之间无重叠节点 (FIFO 分割)
      4. heir (若存在) 要么在某 chains[p] 中要么是 executing
      5. bitmap 与 chains 同步 (I7 的具体层版本)
-/
def well_formed_concrete (c : ConcreteState N) : Prop :=
  -- C1: nodePriorities 键唯一
  Nodup (c.nodePriorities.map Prod.fst)
  ∧
  -- C2: 链表节点都在 nodePriorities 中
  (∀ p : Fin N, ∀ id ∈ (c.chains p).nodes, (id, _) ∈ c.nodePriorities)
  ∧
  -- C3: 不同链表无重叠 (每个节点至多在一个优先级队列中)
  (∀ id p1 p2 : Fin N,
    id ∈ (c.chains p1).nodes ∧ id ∈ (c.chains p2).nodes → p1 = p2)
  ∧
  -- C4: heir 一致性
  (match c.heir with
   | some id =>
     (∃ p, id ∈ (c.chains p).nodes) ∨ c.executing = some id
   | none => True)
  ∧
  -- C5: 位图-链表同步
  (∀ p : Nat, h : p < N →
    c.bitmap.isSet p ↔ (c.chains ⟨p, h⟩).nodes.nonempty)

-- ============================================================================
-- 良构性定理
-- ============================================================================

/-- **relate_state_implies_abstract_valid**: 若 relate_state c u 成立且 c 良构,
    则 u 满足 UEM Valid 不变量。

    这是精化理论的"健全性"定理: 具体层的良构性通过 R 传递给抽象层。
-/
theorem relate_state_implies_abstract_valid (c : ConcreteState N) (u : UEM.State N)
    (hRel : relate_state c u) (hWF : well_formed_concrete c) :
    UEM.Valid u := by
  sorry

/-- **relate_state_well_formed**: relate_state 本身要求双方都良构。

    即: relate_state c u → well_formed_concrete c ∧ UEM.Valid u
-/
theorem relate_state_well_formed (c : ConcreteState N) (u : UEM.State N)
    (hRel : relate_state c u) :
    well_formed_concrete c ∧ UEM.Valid u := by
  sorry

end Mapping
end Refinement
