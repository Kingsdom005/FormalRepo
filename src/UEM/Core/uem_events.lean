-- ============================================================================
-- Expert/Core/uem_events.lean
-- UEM 事件辅助函数
-- ============================================================================
--
-- 提供:
--   - applyEvent: 可计算的事件分发器 (将 Event N 转为 State N → Status × State N)
--   - eventToString: 事件的字符串表示
--   - generateTrace: 随机轨迹生成 (复用 model_check.py 的权重策略)
--
-- 对应 model_check.py 中的 generate_trace() 和 apply_model()
-- ============================================================================

import UEM.Core.uem_types
import UEM.Transitions.uem_transitions

namespace UEM

variable {N : Nat}
variable {M : Nat}

open State Event Status

-- ============================================================================
-- applyEvent: 事件分发器 (声明, 实现在 uem_transitions.lean 中)
-- ============================================================================

/-- **applyEvent**: 将 UEM 事件应用到状态上, 返回 (返回码, 新状态)。

    这是可计算版本的事件执行器, 用于 #eval 运行时校验。
    每个事件的具体语义见 uem_transitions.lean。

    返回码含义 (与 ready_queue.h rq_status_t 一致):
      ok(0)              -- 成功
      errBadArgument(1)  -- 参数非法
      errDuplicateId(2)  -- ID 重复
      errNotFound(3)     -- 未找到
      errBadState(4)     -- 状态错误
      errFull(5)         -- 已满
-/
def applyEvent (s : State N) (e : Event N) : Status × State N :=
  match e with
  | create id p => Transitions.create s id p        -- 见 uem_transitions.lean
  | schedule => let (st, sel) := Transitions.schedule s; (st, sel.2)
  | block => (Transitions.block s).1
  | unblock id => (Transitions.unblock s id).1
  | yield_op => (Transitions.yield_op s).1
  | updatePriority id p => (Transitions.update_priority s id p).1

-- ============================================================================
-- 事件字符串化
-- ============================================================================

/-- 事件的详细字符串表示 (用于 #eval 日志输出) -/
def eventDetail (e : Event N) : String :=
  match e with
  | create id p => s!"Create(id={id}, priority={p.val})"
  | schedule => "Schedule()"
  | block => "Block()"
  | unblock id => s!"Unblock(id={id})"
  | yield_op => "Yield()"
  | updatePriority id p => s!"UpdatePriority(id={id}, new_priority={p.val})"

-- ============================================================================
-- 随机轨迹生成 (线性同余生成器)
-- ============================================================================

/-- 线性同余随机数生成器 (LCG)

    参数:
      a = 1664525 (Numerical Recipes 推荐)
      c = 1013904223
      m = 2^32

    与 model_check.py 使用相同的 LCG 参数以保证轨迹可复现。
-/
def lcgNext (state : UInt32) : UInt32 :=
  1664525 * state + 1013904223

/-- 从 LCG 状态提取 [0, range) 范围内的随机数 -/
def lcgRange (state : UInt32) (range : Nat) : Nat × UInt32 :=
  if range == 0 then (0, state)
  else
    let n := state.toNat % range
    (n, lcgNext state)

/-- **generateTrace**: 生成随机 UEM 事件轨迹。

    参数:
      seed: 随机种子 (UInt32)
      steps: 轨迹长度 (事件数量)
      maxId: 任务 ID 上限 (默认 M)
      maxPrioVal: 优先级最大值 (默认 N-1)

    权重策略 (与 model_check.py generate_trace 一致):
      - schedule: 权重最高 (最常见操作)
      - block / unblock: 中等权重
      - create: 较低权重 (受任务数限制)
      - yield / update_priority: 低权重

    返回: List Event N (长度 = steps)

    用法示例:
      #eval generateTrace 42u32 500  -- 生成 500 步随机轨迹
-/
/-- 通过 natToPriority 安全构造 Create 事件: 若优先级越界则兜底为 schedule -/
def mkCreate (id p : Nat) : Event N :=
  match natToPriority p with
  | some fp => Event.create id fp
  | none => Event.schedule

/-- 通过 natToPriority 安全构造 UpdatePriority 事件: 若优先级越界则兜底为 schedule -/
def mkUpdate (id p : Nat) : Event N :=
  match natToPriority p with
  | some fp => Event.updatePriority id fp
  | none => Event.schedule

/-- 根据当前 rng 状态与权重区间 r1 生成一个事件, 并返回更新后的 rng 状态 -/
def genOne (rng : UInt32) (maxId : Nat) (maxPrioVal : Nat) : Event N × UInt32 :=
  let (r1, rng1) := lcgRange rng 100
  if r1 < 40 then (Event.schedule, rng1)
  else if r1 < 55 then (Event.block, rng1)
  else if r1 < 70 then
    let (id, rng2) := lcgRange rng1 maxId
    (Event.unblock id, rng2)
  else if r1 < 85 then
    let (id, rng2) := lcgRange rng1 maxId
    let (p, rng3) := lcgRange rng2 (maxPrioVal + 1)
    (mkCreate id p, rng3)
  else if r1 < 93 then (Event.yield_op, rng1)
  else
    let (id, rng2) := lcgRange rng1 maxId
    let (p, rng3) := lcgRange rng2 (maxPrioVal + 1)
    (mkUpdate id p, rng3)

def generateTrace (seed : UInt32) (steps : Nat)
    (maxId : Nat := M) (maxPrioVal : Nat := N - 1) : List (Event N) :=
  let rec go (rng : UInt32) (acc : List (Event N)) (k : Nat) : List (Event N) :=
    if k == 0 then acc.reverse
    else
      let (e, rng') := genOne rng maxId maxPrioVal
      go rng' (e :: acc) (k - 1)
  go seed [] steps

-- ============================================================================
-- 预定义轨迹 (用于 #eval 测试)
-- ============================================================================

/-- **demoEvents**: 20 步演示轨迹, 覆盖全部 6 种事件类型。

    设计目标:
      1. 覆盖所有 6 种事件 (create/schedule/block/unblock/yield/update_priority)
      2. 包含成功路径和错误路径
      3. 展示状态演化的完整生命周期:
         创建 → 就绪 → 调度运行 → 阻塞 → 唤醒 → 让步 → 优先级变更
      4. 触发边界条件 (空队列调度、重复 ID、无效优先级等)

    步骤说明:
      Step  1: Create(1, 6)     -- 创建任务 1, 优先级 6 (中等)
      Step  2: Create(2, 3)     -- 创建任务 2, 优先级 3 (较高)
      Step  3: Schedule          -- 选任务 2 (p=3 最高)
      Step  4: Create(3, 4)     -- 创建任务 3, 优先级 4
      Step  5: Block             -- 阻塞当前运行的任务 2
      Step  6: Schedule          -- 选任务 3 (p=4, 就绪中最高)
      Step  7: Unblock(2)       -- 唤醒任务 2
      Step  8: Schedule          -- 选任务 2 (p=3 > p=4, 抢占!)
      Step  9: Yield             -- 任务 2 移到队尾
      Step 10: Create(4, 1)     -- 创建任务 4, 优先级 1 (最高!)
      Step 11: Schedule          -- 选任务 4 (p=1 最高优先级)
      Step 12: Block             -- 阻塞任务 4
      Step 13: UpdatePriority(3, 0) -- 任务 3 优先级改为 0 (最高)
      Step 14: Unblock(4)       -- 唤醒任务 4
      Step 15: Schedule          -- 选任务 3 (p=0 绝对最高)
      Step 16: Create(1, 2)     -- 错误! ID 1 已存在 → errDuplicateId
      Step 17: Schedule          -- 再次调度 (验证幂等性)
      Step 18: Block             -- 错误! 无运行任务 (若 step 17 选了任务 3 并已 block)
                                 -- 或正常 block (取决于状态)
      Step 19: Unblock(99)      -- 错误! ID 99 不存在 → errNotFound
      Step 20: UpdatePriority(2, 9) -- 错误! 优先级超出范围 (N=8 时)
-/
def demoEvents : List Event N :=
  [
    mkCreate 1 6,           -- Step  1: 创建任务 1, p=6
    mkCreate 2 3,           -- Step  2: 创建任务 2, p=3
    schedule,               -- Step  3: 调度 (应选 2)
    mkCreate 3 4,           -- Step  4: 创建任务 3, p=4
    block,                  -- Step  5: 阻塞当前 (任务 2)
    schedule,               -- Step  6: 调度 (应选 3)
    unblock 2,              -- Step  7: 唤醒任务 2
    schedule,               -- Step  8: 调度 (应选 2, p=3 抢占 p=4)
    yield_op,               -- Step  9: 让步
    mkCreate 4 1,           -- Step 10: 创建任务 4, p=1 (最高)
    schedule,               -- Step 11: 调度 (应选 4, p=1)
    block,                  -- Step 12: 阻塞任务 4
    mkUpdate 3 0,           -- Step 13: 任务 3 改为 p=0
    unblock 4,              -- Step 14: 唤醒任务 4
    schedule,               -- Step 15: 调度 (应选 3, p=0)
    mkCreate 1 2,           -- Step 16: 重复 ID (运行时 errDuplicateId)
    schedule,               -- Step 17: 调度
    block,                  -- Step 18: 阻塞 (可能成功或失败)
    unblock 99,             -- Step 19: 错误! 不存在 (运行时 errNotFound)
    mkUpdate 2 9            -- Step 20: 若 N>9 有效, 否则运行时兜底的 schedule
  ]

/-- **boundaryEvents**: 50 步压力测试轨迹, 聚焦边界条件:

    - 空队列上的各种操作
    - 满队列时的 create
    - 连续 block/unblock 循环
    - 大量同优先级任务的 FIFO 顺序验证
    - 优先级从 0 到 N-1 全覆盖
-/
def boundaryEvents : List Event N :=
  -- 第一阶段: 快速填满任务槽 (假设 M=16)
  (rangeList 16).map (fun i =>
    mkCreate (i + 1) (i % N))
  ++
  -- 第二阶段: 尝试创建第 17 个任务 (应该 errFull)
  [mkCreate 17 0]
  ++
  -- 第三阶段: 调度循环 (验证 FIFO 顺序)
  (rangeList 20).map (fun _ => schedule)
  ++
  -- 第四阶段: 阻塞/唤醒交替
  (rangeList 10).bind (fun i =>
    if i % 2 == 0 then [block] else [unblock ((i / 2) % 16 + 1)])
  ++
  -- 第五阶段: 优先级动态调整
  (rangeList 8).map (fun i =>
    mkUpdate (i + 1) ((N - 1 - i) % N))
  ++
  -- 第六阶段: Yield 压力测试
  (rangeList 5).map (fun _ => yield_op)

end UEM
