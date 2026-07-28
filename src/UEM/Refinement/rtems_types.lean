-- ============================================================================
-- Expert/Refinement/rtems_types.lean
-- RTEMS 具体层数据结构定义
-- ============================================================================
--
-- 定义 RTEMS DPS 调度器的具体数据结构 (对应 C 源码中的实际实现):
--
--   1. BitmapState: 16×16 两级优先级位图 (Priority_bit_map_Control)
--   2. ChainState: 侵入式双向链表 (Chain_Control)
--   3. ConcreteState N: 完整的具体状态 (Bitmap + Chains + Heir + Nodes)
--
-- 同时提供:
--   - 位图操作: bitmapAdd / bitmapRemove / bitmapGetHighest
--   - 链表操作: chainAppend / chainExtract / chainFirst
--   - concrete_step: 具体层迁移函数 (与 UEM 层 step 对应)
--
-- 对应论文 §4.1 "具体模型"
-- ============================================================================

import UEM.Core.uem_types

namespace UEM.Refinement

variable {N : Nat}
variable {M : Nat}

open UEM.State UEM.Event UEM.Status

-- ============================================================================
-- 1. BitmapState: 优先级位图
-- ============================================================================

/-- **BitmapState**: RTEMS 16×16 两级优先级位图的 Lean 建模。

    对应 RTEMS 源码:
      prioritybitmap.h:
        typedef struct {
          unsigned long bit_map[16];    -- 16 个 minor 位图, 每个 16 位
          unsigned long major_bitmap;     -- 1 个 major 位图, 16 位
        } Priority_bit_map_Control;

    结构:
      - major: UInt16 (16 位),每位代表一组 16 个优先级
               bit i = 1 ⇔ 第 i 组(优先级 i*16 ~ i*16+15)中至少有一个非空队列
      - minors: Array 16 UInt16, 每个 16 位
                minors[i] 的第 j 位 = 1 ⇔ 优先级 i*16+j 的就绪队列非空

    O(1) 最高优先级查找算法:
      1. 找到 major 中最高置位 → 组号 g (ctz 或 builtin_ctz)
      2. 找到 minors[g] 中最高置位 → 组内偏移 o
      3. 返回优先级 = g * 16 + o

    注: 本模型简化了实际的位运算 (使用 List Bool 而非 UInt64),
         但保留了完整的两级结构语义。
-/
structure BitmapState where
  major : Nat                            -- Major bitmap (16 位, 用 Nat 模拟)
  minors : List Nat                      -- 16 个 Minor bitmap (各 16 位)
deriving Repr, DecidableEq

/-- 第 g 位对应的掩码 2^g -/
def bitMask : Nat → Nat
  | 0 => 1
  | k + 1 => bitMask k * 2

/-- 置位: 若第 g 位为 0 则置 1 -/
def setBitNat (n g : Nat) : Nat :=
  if (n / bitMask g) % 2 == 0 then n + bitMask g else n

/-- 清位: 若第 g 位为 1 则清 0 -/
def clearBitNat (n g : Nat) : Nat :=
  if (n / bitMask g) % 2 == 1 then n - bitMask g else n

/-- 测试第 g 位 -/
def testBitNat (n g : Nat) : Bool :=
  (n / bitMask g) % 2 == 1

namespace BitmapState

/-- 创建空位图 (所有队列为空) -/
def empty : BitmapState where
  major := 0
  minors := List.replicate 16 0

/-- **bitmapAdd**: 设置优先级 p 对应的位 (标记该优先级队列非空)。

    对应 _Priority_bit_map_Add(bitmap, &information->Priority_map)。
    操作:
      1. 计算组号 g = p / 16, 组内偏移 o = p % 16
      2. 设置 minors[g] 的第 o 位为 1
      3. 设置 major 的第 g 位为 1
-/
def bitmapAdd (b : BitmapState) (p : Nat) : BitmapState :=
  if h : p < 256 then  -- 位图最多支持 256 级优先级
    let gNat : Nat := p / 16
    let oNat : Nat := p % 16
    let newMinor := setBitNat (b.minors.get! gNat) oNat
    let newMinors := b.minors.set gNat newMinor
    let newMajor := setBitNat b.major gNat
    { b with minors := newMinors, major := newMajor }
  else b  -- 超出范围, 不变

/-- **bitmapRemove**: 清除优先级 p 对应的位 (标记该优先级队列为空)。

    对应 _Priority_bit_map_Remove(bitmap, &information->Priority_map)。
    操作:
      1. 计算组号 g = p / 16, 组内偏移 o = p % 16
      2. 清除 minors[g] 的第 o 位为 0
      3. 若 minors[g] 变为 0, 则清除 major 的第 g 位
-/
def bitmapRemove (b : BitmapState) (p : Nat) : BitmapState :=
  if h : p < 256 then
    let gNat : Nat := p / 16
    let oNat : Nat := p % 16
    let newMinor := clearBitNat (b.minors.get! gNat) oNat
    let newMinors := b.minors.set gNat newMinor
    -- 仅当整个 minor 组变零时才清 major 位
    let newMajor := if newMinor == 0 then clearBitNat b.major gNat else b.major
    { b with minors := newMinors, major := newMajor }
  else b

/-- **bitmapGetHighest**: O(1) 查找最高非空优先级。

    对应 _Priority_bit_map_Get_highest(bitmap)。
    算法:
      1. 从 major 的最低位(位0=最高优先级组)开始找第一个置位 → g
      2. 从 minors[g] 的最低位开始找第一个置位 → o
      3. 返回 Some(g * 16 + o), 若全零则返回 None

    注: 这里用线性扫描模拟 ctz (Count Trailing Zeros),
         实际硬件用专用指令实现 O(1)。
-/
def bitmapGetHighest (b : BitmapState) : Option Nat :=
  -- 扫描 major 找第一个置位 (从位 0 开始 = 最高优先级组)
  match findFirst (fun g => testBitNat b.major g) (rangeList 16) with
  | none => none
  | some g =>
    -- 在 minors[g] 中找第一个置位
    match findFirst (fun o => testBitNat (b.minors.get! g) o) (rangeList 16) with
    | none => none  -- 不应该发生 (major 置位保证 minor 非零)
    | some o => some (g * 16 + o)

/-- 检查某优先级的位是否被设置 -/
def isSet (b : BitmapState) (p : Nat) : Bool :=
  if h : p < 256 then
    let g := p / 16
    let o := p % 16
    testBitNat (b.minors.get! g) o
  else false

end BitmapState

-- ============================================================================
-- 2. ChainState: 侵入式链表
-- ============================================================================

/-- **ChainState**: RTEMS 侵入式双向链表的 Lean 建模。

    对应 RTEMS 源码:
      chain.h:
        typedef struct Chain_Node {
          struct Chain_Node *next;   -- 后继指针
          struct Chain_Node *previous; -- 前驱指针
        } Chain_Node;

        typedef struct {
          Chain_Node *head;           -- 队头
          Chain_Node *tail;           -- 队尾 (用于 O(1) 追加)
          *permanent_null;            -- 哨兵节点
        } Chain_Control;

    简化建模: 用 List Nat 表示链表节点的遍历顺序,
             忽略具体的 next/previous 指针细节。
             这足以表达 FIFO 语义和精化关系所需的投影函数。
-/
structure ChainState where
  nodes : List Nat    -- 链表节点 ID 序列 (从头到尾的遍历顺序)
deriving Repr, DecidableEq, Inhabited

namespace ChainState

/-- 创建空链表 -/
def empty : ChainState where
  nodes := []

/-- **chainAppend**: 将节点追加到链表尾部 (O(1))。

    对应 _Chain_Append_unprotected(chain, node)。
    RTEMS 实现: tail->next = node; node->previous = tail; tail = node;
-/
def chainAppend (c : ChainState) (node : Nat) : ChainState :=
  { c with nodes := c.nodes ++ [node] }

/-- **chainExtract**: 从链表中摘除指定节点。

    对应 _Chain_Extract_unprotected(node)。
    若节点不存在则链表不变。
-/
def chainExtract (c : ChainState) (node : Nat) : ChainState :=
  { c with nodes := c.nodes.erase node }

/-- **chainFirst**: 取链表头节点 (不移除)。

    对应 _Chain_First(chain)。
    返回队头 (最早入队的节点), 空链表返回 none。
-/
def chainFirst (c : ChainState) : Option Nat :=
  c.nodes.head?

/-- 链表是否为空 -/
def isEmpty (c : ChainState) : Bool :=
  c.nodes == []

/-- 链表长度 -/
def length (c : ChainState) : Nat :=
  c.nodes.length

end ChainState

-- ============================================================================
-- 3. ConcreteState N: 完整的具体状态
-- ============================================================================

/-- **ConcreteState N**: RTEMS DPS 调度器的完整具体状态。

    字段                    类型              含义                     RTEMS 对应
    ──────────────────────────────────────────────────────────────────────
    bitmap                   BitmapState       优先级位图               Priority_bit_map_Control
    chains                   Array N ChainState 就绪链表数组             Ready[] (Chain_Control 数组)
    heir                     Option TaskId      当前继承线程(被选中运行)  _Thread_Heir
    executing                Option TaskId      当前正在执行线程          _Thread_Executing
    nodePriorities           List (TaskId × Nat) 各节点的优先级值(Nat)    Scheduler_Node.Base.priority

    注意: nodePriorities 用 Nat (而非 Fin N) 是因为 RTEMS 内部可能
          使用 unmapped priority (经过 Map_priority 转换后的值)。
          UEM 抽象层的 Fin N 是 mapped priority (映射后 [0, N-1])。
-/
structure ConcreteState (N : Nat) where
  bitmap : BitmapState                           -- 优先级位图
  chains : List ChainState                        -- 每个优先级的就绪链表
  heir : Option TaskId                            -- 继承线程 (调度选中)
  executing : Option TaskId                       -- 正在执行线程
  nodePriorities : List (TaskId × Nat)            -- 节点优先级 (unmapped)
deriving Repr, DecidableEq

namespace ConcreteState

/-- 创建初始具体状态 (空系统) -/
def init : ConcreteState N where
  bitmap := BitmapState.empty
  chains := List.replicate N ChainState.empty
  heir := none
  executing := none
  nodePriorities := []

/-- **concrete_step**: 具体层迁移函数 (与 UEM applyEvent 对应)。

    每个 RTEMS 操作的具体语义:

    | UEM Event N        | RTEMS 具体操作                                    |
    |-------------------|----------------------------------------------------|
    | Create(id,p)      | Node_initialize + Enqueue(Ready[p]) + bitmapAdd(p) |
    | Schedule          | Schedule_body: Get_highest→First→Update_heir       |
    | Block             | Generic_block: Extract+条件Schedule                 |
    | Unblock(id)       | Ready_queue_update?+Enqueue+条件Update_heir         |
    | Yield             | Extract+Append(同优先级队尾)+Schedule               |
    | UpdatePriority(id,p) | 更新 node.priority + 队列迁移 + 位图更新        |

    返回 Option ConcreteState N:
      some c' = 成功执行后的新状态
      none = 操作失败或未执行 (如非法参数)
-/
  /-- 辅助: 获取 heir 所在的链表位置 -/
  def getHeirChain (s : ConcreteState N) (id : TaskId) : Option (Nat × ChainState) :=
    match s.heir with
    | some hid =>
      if hid == id then
        findFirst (fun p => List.elem id (s.chains.get! p.val).nodes) (finRangeList N)
          |>.map (fun p => (p.val, s.chains.get! p.val))
      else none
    | none => none

  /-- **stepFn**: 具体层单步迁移计算函数。
     返回 some s' 表示操作成功执行, none 表示操作未执行/失败 (如非法参数)。 -/
  def stepFn : ConcreteState N → Event N → Option (ConcreteState N)
    | s, UEM.Event.create id p =>
        let pVal := p.val
        if findFirst (fun np => np.1 = id) s.nodePriorities != none then none
        else if !(s.nodePriorities.length < M) then none
        else
          let newPrios := s.nodePriorities ++ [(id, pVal)]
          let newChain := (s.chains.get! pVal).chainAppend id
          let newBitmap := s.bitmap.bitmapAdd pVal
          some { s with chains := s.chains.set pVal newChain, bitmap := newBitmap, nodePriorities := newPrios }
    | s, UEM.Event.schedule =>
        match s.bitmap.bitmapGetHighest with
        | none => none
        | some p =>
          match (s.chains.get! p).chainFirst with
          | none => none
          | some id => some { s with heir := some id }
    | s, UEM.Event.block =>
        match s.executing with
        | none => none
        | some id =>
          match s.getHeirChain id with
          | none => some s
          | some (p, _) =>
            let newChain := (s.chains.get! p).chainExtract id
            let newBitmap := if newChain.isEmpty then s.bitmap.bitmapRemove p else s.bitmap
            some { s with chains := s.chains.set p newChain, bitmap := newBitmap, executing := none, heir := none }
    | s, UEM.Event.unblock id =>
        match findFirst (fun np => np.1 = id) s.nodePriorities with
        | none => none
        | some (_, p) =>
          let newChain := (s.chains.get! p).chainAppend id
          let newBitmap := s.bitmap.bitmapAdd p
          some { s with chains := s.chains.set p newChain, bitmap := newBitmap }
    | s, UEM.Event.yield_op =>
        match s.executing with
        | none => none
        | some id =>
          match s.getHeirChain id with
          | none => some s
          | some (p, _) =>
            let newChain := ((s.chains.get! p).chainExtract id).chainAppend id
            some { s with chains := s.chains.set p newChain }
    | s, UEM.Event.updatePriority id p =>
        match findFirst (fun np => np.1 = id) s.nodePriorities with
        | none => none
        | some (_, oldP) =>
          let pVal := p.val
          if oldP == pVal then some s
          else
            let removedChain := (s.chains.get! oldP).chainExtract id
            let removedBitmap := if removedChain.isEmpty then s.bitmap.bitmapRemove oldP else s.bitmap
            let newChain := (s.chains.get! pVal).chainAppend id
            let newBitmap := removedBitmap.bitmapAdd pVal
            let newPrios := s.nodePriorities.map (fun np => if np.1 = id then (id, pVal) else np)
            some { s with chains := (s.chains.set oldP removedChain).set pVal newChain,
                           bitmap := newBitmap, nodePriorities := newPrios }

  /-- **concrete_step**: 具体层迁移关系 (stepFn 成功返回 s')。 -/
  def concrete_step (s : ConcreteState N) (e : Event N) (s' : ConcreteState N) : Prop :=
    @stepFn N M s e = some s'

end ConcreteState

end Refinement
