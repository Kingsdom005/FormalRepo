-- ============================================================================
-- Expert/Core/uem_types.lean
-- UEM 核心类型定义
-- ============================================================================
--
-- 定义 RTEMS DPS 调度器的 UEM 抽象模型所需的全部基础类型:
--   - TaskId: 任务标识符
--   - Priority N(N): 参数化优先级 (0 = 最高, N-1 = 最低)
--   - Status: 操作返回码 (对齐 ready_queue.h rq_status_t)
--   - State N: UEM 抽象状态 (running / ready[p] / blocked / priority)
--   - Event N: UEM 事件归纳类型 (6 种操作)
--   - 实例化: Demo (N=8,M=16) 和 RTEMS (N=256,M=256)
--
-- 对应论文 §3.2 "抽象模型定义"
-- ============================================================================

namespace UEM

-- ============================================================================
-- 基础类型别名
-- ============================================================================

/-- 任务标识符 (自然数) -/
abbrev TaskId := Nat

/-- 默认最大任务数 (对应 RQ_MAX_TASKS = 16) -/
def DefaultMaxTasks : Nat := 16

-- ============================================================================
-- 优先级 (参数化)
-- ============================================================================

variable {N : Nat}

/-- 优先级类型: Fin N 表示 [0, N-1] 范围内的有限自然数。
    0 = 最高优先级, N-1 = 最低优先级。
    对应 RTEMS 的 Priority_Control (CONFIGURE_MAXIMUM_PRIORITY + 1 级)。 -/
abbrev Priority (n : Nat) := Fin n

/-- 生成 [0, n) 内所有 Fin n 值的列表, 用于遍历所有优先级 -/
def finRangeList (n : Nat) : List (Fin n) :=
  match n with
  | 0 => []
  | k + 1 =>
    (finRangeList k).map
        (fun x : Fin k => ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_succ k)⟩)
      ++ [⟨k, Nat.lt_succ_self k⟩]

/-- 列表中无重复元素, 用于不变量 (替代不存在的 List.Nodup) -/
def Nodup {α : Type} [BEq α] : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Nodup xs

/-- Nodup 的可计算 (Bool) 版本, 用于 validb 等运行时校验 -/
def nodupb {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(List.elem x xs) && nodupb xs

/-- 返回列表中首个满足布尔谓词的元素 (替代 List.find?) -/
def findFirst {α : Type} (p : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if p x then some x else findFirst p xs

/-- [0, n) 的自然数列表 (替代不存在的 List.range) -/
def rangeList : Nat → List Nat
  | 0 => []
  | k + 1 => rangeList k ++ [k]

/-- 将优先级转为自然数 (用于比较大小) -/
def priorityToNat (p : Priority N) : Nat := p.val

/-- 自然数转优先级 (安全版本, 返回 Option) -/
def natToPriority (n : Nat) : Option (Priority N) :=
  if h : n < N then some ⟨n, h⟩ else none

instance : LT (Priority N) where
  lt a b := a.val < b.val

instance : LE (Priority N) where
  le a b := a.val ≤ b.val

instance : DecidableRel (@LT.lt (Priority N) _) := inferInstance

-- ============================================================================
-- 返回码 (Status)
-- ============================================================================

/-- 操作返回码, 与 ready_queue.h rq_status_t 枚举严格一一对应:

    | 数值 | 名字                    | 含义                          |
    |------|------------------------|-------------------------------|
    | 0    | ok                     | 成功                         |
    | 1    | errBadArgument         | 参数非法 (如优先级超出范围)     |
    | 2    | errDuplicateId         | 任务 ID 重复                  |
    | 3    | errNotFound             | 找不到对象 (空队列/不存在ID)   |
    | 4    | errBadState            | 状态不对 (如 block 无运行任务) |
    | 5    | errFull                 | 任务槽满 (≥ MAX_TASKS)        |

    源码位置: ready_queue.h 第 33-40 行 typedef enum rq_status_t
-/
inductive Status : Type where
  | ok               : Status          -- 0: 成功
  | errBadArgument   : Status          -- 1: 参数非法
  | errDuplicateId   : Status          -- 2: ID 重复
  | errNotFound      : Status          -- 3: 未找到
  | errBadState      : Status          -- 4: 状态错误
  | errFull          : Status          -- 5: 已满
deriving Repr, DecidableEq

namespace Status

/-- 返回码对应的数值 (用于与 C 层 rc 比对) -/
def toNat : Status → Nat
  | ok => 0
  | errBadArgument => 1
  | errDuplicateId => 2
  | errNotFound => 3
  | errBadState => 4
  | errFull => 5

/-- 数值转返回码 (安全版本) -/
def statusOfNat (n : Nat) : Status :=
  match n with
  | 0 => ok
  | 1 => errBadArgument
  | 2 => errDuplicateId
  | 3 => errNotFound
  | 4 => errBadState
  | _ => errFull  -- ≥5 都映射为 errFull

/-- 判断返回码是否表示成功 -/
def isSuccess : Status → Bool
  | ok => true
  | _ => false

/-- 判断返回码是否表示错误 -/
def isError : Status → Bool
  | ok => false
  | _ => true

/-- 返回码的中文描述 (用于 #eval 输出) -/
def toString : Status → String
  | ok => "OK(0)"
  | errBadArgument => "ERR_BAD_ARGUMENT(1)"
  | errDuplicateId => "ERR_DUPLICATE_ID(2)"
  | errNotFound => "ERR_NOT_FOUND(3)"
  | errBadState => "ERR_BAD_STATE(4)"
  | errFull => "ERR_FULL(5)"

end Status

-- ============================================================================
-- UEM 抽象状态 (State N)
-- ============================================================================

/-- UEM 抽象状态, 包含四个核心分量 (对应 README §2 UEM 定义):

    字段              类型                   含义                      RTEMS 对应
    ──────────────────────────────────────────────────────────────────────
    running           Option TaskId          当前运行的任务 ID          _Thread_Heir
    ready             Fin N → List TaskId     按优先级分组的就绪队列     Ready[] 链表数组
    blocked           List TaskId             阻塞任务集合                (隐式: 不在ready也不running)
    prio              List (TaskId × Priority N) 任务→优先级映射           Scheduler_Node.Base.priority

    不变量约束见 uem_invariants.lean (I1-I10)
-/
structure State (N : Nat) : Type where
  running : Option TaskId                                    -- 当前运行任务 (单处理器至多一个)
  ready   : Fin N → List TaskId                               -- 就绪队列 (按优先级分组, 同组 FIFO)
  blocked : List TaskId                                        -- 阻塞集合 (无序)
  prio    : List (TaskId × Priority N)                           -- 任务→优先级映射 (键唯一)

namespace State

/-- 创建初始状态 (空系统, 无任务) -/
def init : State N where
  running := none
  ready := fun _ => []
  blocked := []
  prio := []

/-- 获取所有已存在的任务 ID 集合 (dom(prio)) -/
def existingIds (s : State N) : List TaskId :=
  s.prio.map Prod.fst

/-- 获取所有在就绪队列中的任务 ID (⋃ ready[p]) -/
def readyIds (s : State N) : List TaskId :=
  (finRangeList N).bind fun p => s.ready p

/-- 获取当前运行任务的 ID (若存在) -/
def runningId (s : State N) : Option TaskId :=
  s.running

/-- 查询指定任务的优先级 -/
def getPriority (s : State N) (id : TaskId) : Option (Priority N) :=
  s.prio.lookup id

/-- 查询指定任务的状态字符串 (用于调试输出) -/
def taskStatusStr (s : State N) (id : TaskId) : String :=
  if s.running == some id then "RUNNING"
  else if List.elem id s.readyIds then "READY"
  else if List.elem id s.blocked then "BLOCKED"
  else if List.elem id s.existingIds then "UNUSED"
  else "UNKNOWN"

/-- 统计总任务数 -/
def taskCount (s : State N) : Nat :=
  s.prio.length

end State

-- ============================================================================
-- UEM 事件 (Event N)
-- ============================================================================

/-- UEM 事件归纳类型, 对应 RTEMS 调度器的六种原子操作:

    | 事件              | 参数           | 含义                              | RTEMS 对应 |
    |-------------------|---------------|-----------------------------------|-----------|
    | Create            | id, priority  | 创建新任务并加入就绪队列           | rtems_task_create + enqueue |
    | Schedule          | —             | 从就绪队列选最高优先级任务运行       | _Scheduler_priority_Schedule_body |
    | Block             | —             | 阻塞当前运行任务                   | _Scheduler_priority_Block |
    | Unblock           | id            | 唤醒阻塞任务回到就绪队列           | _Scheduler_priority_Unblock |
    | Yield             | —             | 当前任务放弃 CPU, 移到同优先级队尾  | _Scheduler_priority_Yield |
    | UpdatePriority    | id, newPrio   | 动态变更任务优先级                 | _Scheduler_Update_priority |

    注意: 这些是 UEM 层的抽象事件, 每个 RTEMS 函数调用可能包含多个 UEM 事件
    (例如 Generic_block = Extract + 条件 Schedule)
-/
inductive Event (N : Nat) : Type where
  | create         : TaskId → Priority N → Event N       -- Create(id, priority)
  | schedule       : Event N                             -- Schedule (调度决策)
  | block          : Event N                             -- BlockCurrent (阻塞当前)
  | unblock        : TaskId → Event N                    -- Unblock(id)
  | yield_op       : Event N                             -- Yield (让步)
  | updatePriority : TaskId → Priority N → Event N         -- UpdatePriority(id, newPrio)
deriving Repr, DecidableEq

namespace Event

/-- 事件的中文描述 (用于 #eval 输出) -/
def toString : Event N → String
  | create id p => s!"Create({id}, {p.val})"
  | schedule => "Schedule()"
  | block => "Block()"
  | unblock id => s!"Unblock({id})"
  | yield_op => "Yield()"
  | updatePriority id p => s!"UpdatePriority({id}, {p.val})"

/-- 获取事件涉及的第一个任务 ID (若有) -/
def primaryId : Event N → Option TaskId
  | create id _ => some id
  | schedule => none
  | block => none
  | unblock id => some id
  | yield_op => none
  | updatePriority id _ => some id

/-- 获取事件涉及的第二个任务 ID (若有) -/
def secondaryId : Event N → Option TaskId
  | _ => none

end Event

-- ============================================================================
-- 实例化配置
-- ============================================================================

section Instances

/-- Demo 实例: N=8 优先级 (0~7), M=16 最大任务数。
    对应 ready_queue_demo/model_check.py 和 ready_queue.c 的配置。 -/
def DemoConfig : Nat × Nat := (8, 16)

/-- RTEMS 实例: N=256 优先级 (0~255), M=256 最大任务数。
    对应实际 RTEMS 微内核的默认配置 (CONFIGURE_MAXIMUM_PRIORITY = 255)。 -/
def RTEMSConfig : Nat × Nat := (256, 256)

end Instances

-- ============================================================================
-- 快照输出格式 (与 model_check.py snapshot() 对齐)
-- ============================================================================

/-- 将 State N 格式化为 JSON 风格快照 (用于 #eval 输出和差分比对)。

    输出格式与 model_check.py Model.snapshot() 完全一致:
    {
      "current": <running 或 null>,
      "ready": [{"id": <tid>, "priority": <p>}, ...],
      "blocked": [<tid>, ...]
    }

    ready 列表按优先级从低到高排列 (p=0 在前, 即最高优先级在前)。
-/
def State.snapshotJson (s : State N) : String :=
  let currentStr := match s.running with
    | some id => toString id
    | none => "null"
  let readyEntries := (finRangeList N).bind fun p =>
    (s.ready p).map fun id =>
      "{\"id\": " ++ toString id ++ ", \"priority\": " ++ toString p.val ++ "}"
  let readyStr := "[" ++ ", ".intercalate readyEntries ++ "]"
  let blockedStr := "[" ++ ", ".intercalate (s.blocked.map toString) ++ "]"
  "{\"current\": " ++ currentStr ++ ", \"ready\": " ++ readyStr ++ ", \"blocked\": " ++ blockedStr ++ "}"

end UEM
