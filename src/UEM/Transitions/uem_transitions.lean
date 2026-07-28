-- ============================================================================
-- Expert/Transitions/uem_transitions.lean
-- UEM 迁移函数 (可计算版本)
-- ============================================================================
--
-- 实现 6 个 UEM 事件的可计算迁移函数, 语义严格对齐:
--   - model_check.py 中 Model 类的 create/schedule/block/unblock 方法
--   - RTEMS schedulerpriorityimpl.h 中的内联操作
--
-- 每个函数返回:
--   Status × State N (或 Status × Option TaskId × State N, 对 schedule)
--
-- 函数列表:
--   1. create:      创建新任务并加入就绪队列
--   2. findHighest: 找到最高优先级非空队列及其队头
--   3. schedule:    调度决策 (选最高优先级任务运行)
--   4. block:       阻塞当前运行任务
--   5. unblock:     唤醒阻塞任务
--   6. yield_op:    当前任务让步 (同优先级 FIFO 重排)
--   7. update_priority: 动态变更任务优先级
--
-- 对应论文 §3.4 "迁移语义"
-- ============================================================================

import UEM.Core.uem_types
import UEM.Core.uem_invariants

namespace UEM.Transitions

variable {N : Nat}
variable {M : Nat}

open UEM.State UEM.Event UEM.Status

-- ============================================================================
-- 1. Create: 创建新任务
-- ============================================================================

/-- **create**: 创建新任务并加入对应优先级的就绪队列。

    参数:
      s: 当前状态
      task_id: 新任务的 ID
      p: 新任务的优先级 (0 = 最高)

    前置条件检查 (按顺序):
      1. 若 task_id 已存在于 prio → errDuplicateId (I1 键唯一性)
      2. 若 prio.length ≥ M → errFull (I6 任务数上界)
      3. 否则 → ok, 将 (task_id, p) 加入 prio 并追加到 ready[p] 队尾

    后置状态变化:
      - prio := prio ++ [(task_id, p)]          -- 新增映射
      - ready[p] := ready[p] ++ [task_id]        -- 入队 (FIFO 队尾)
      - running / blocked 不变

    RTEMS 对应:
      - rtems_task_create() → _Scheduler_Node_initialize()
      → _Scheduler_Ready_queue_enqueue() (schedulerpriorityimpl.h Enqueue)
      - ready_queue.c: rq_create() 第 X 行

    model_check.py 对应:
      Model.create(self, task_id, p) 方法
-/
def create (s : State N) (task_id : TaskId) (p : Priority N) : Status × State N :=
  -- 检查 1: ID 是否已存在
  if s.getPriority task_id |>.isSome then
    (errDuplicateId, s)
  -- 检查 2: 任务数是否已达上限
  else if s.taskCount ≥ M then
    (errFull, s)
  -- 成功: 创建任务并加入就绪队列
  else
    let newPrio := s.prio ++ [(task_id, p)]
    let newReady := fun q : Fin N =>
      if q == p then s.ready q ++ [task_id]
      else s.ready q
    (ok, { s with prio := newPrio, ready := newReady })

-- ============================================================================
-- 2. findHighest: 查找最高优先级非空队列
-- ============================================================================

/-- **findHighest**: 找到当前最高优先级的非空就绪队列及其队头任务。

    算法: 从 p = 0 (最高优先级) 开始扫描, 找到第一个非空 ready[p],
          返回该优先级和其队头 (FIFO: 列表第一个元素)。

    返回值:
      some (p, task_id): 找到最高优先级 p 及其队头任务 task_id
      none: 所有就绪队列均为空 (系统空闲)

    复杂度: O(N), 其中 N 为优先级数。
           RTEMS 实际用位图实现 O(1) 查找 (prioritybitmap.h),
           但 UEM 抽象层不关心具体数据结构。

    RTEMS 对应:
      - schedulerpriorityimpl.h: _Scheduler_priority_Ready_queue_first()
        → _Priority_bit_map_Get_highest() + _Chain_First()
      - prioritybitmapimpl.h: O(1) 两级位图查找

    SC1 定理保证: 返回的 p 是所有非空队列中优先级最高的。
    SC2 定理保证: 返回的 task_id 是 ready[p] 的队头 (最先入队的)。
-/
def findHighest (s : State N) : Option (Priority N × TaskId) :=
  go 0 where
    go (i : Nat) : Option (Priority N × TaskId) :=
      if h : i < N then
        let p : Fin N := ⟨i, h⟩
        if s.ready p ≠ [] then
          some (p, s.ready p.head!)
        else
          go (i + 1)
      else none
    termination_by (N - i)

-- ============================================================================
-- 3. Schedule: 调度决策
-- ============================================================================

/-- **schedule**: 执行一次调度决策——从就绪队列选最高优先级任务运行。

    算法:
      1. 若当前有运行任务 (running ≠ none):
         a. 将其放回它自己优先级队列的**队尾** (FIFO 重排)
            (RTEMS: schedule 时先 Extract 再 Append 到同优先级队尾)
      2. 用 findHighest 选出新的运行任务 (最高优先级队头)
      3. 更新 running = 新选中的任务

    返回值:
      (Status, Option TaskId, State N):
        - Status: ok (成功选中) 或 errNotFound (就绪队列为空)
        - Option TaskId: 被选中的任务 ID (some 表示成功, none 表示失败)
        - State N: 新状态

    特殊情况:
      - 就绪队列为空 → errNotFound, running 变为 none, 状态其余不变
      - 无运行任务且就绪非空 → 直接从就绪队列选 (跳过步骤 1)

    RTEMS 对应:
      - schedulerpriorityimpl.h: _Scheduler_priority_Schedule_body(scheduler, thread, force)
        L234-244:
          1. context ← 获取 Scheduler_priority_Context
          2. index ← _Priority_bit_map_Get_highest(&context->Bit_map)
          3. first ← _Chain_First(&context->Ready[index])
          4. _Scheduler_Update_heir(scheduler, first, force)
      - 注意: RTEMS 的 Schedule_body 不负责将旧 heir 放回就绪,
              这是在调用方 (如 yield 或 block 触发重调度时) 已处理的。
              但在 UEM 抽象层, 我们将 "放回旧 running" 作为 schedule 的一部分,
              以保持原子性和简化模型。

    model_check.py 对应:
      Model.schedule(self) 方法
-/
def schedule (s : State N) : Status × Option TaskId × State N :=
  -- 步骤 1: 将当前运行任务放回其优先级队列队尾
  let sAfterPutback :=
    match s.running with
    | some id =>
      match s.getPriority id with
      | some p =>
        let newReady := fun q : Fin N =>
          if q == p then s.ready q ++ [id]
          else s.ready q
        { s with ready := newReady, running := none }
      | none => s  -- 不应该发生 (I2 保证 running 在 prio 中)
    | none => s
  -- 步骤 2: 查找最高优先级就绪任务
  match findHighest sAfterPutback with
  | some (p, id) =>
    -- 成功: 选中任务 id, 更新 running
    (ok, some id, { sAfterPutback with running := some id })
  | none =>
    -- 就绪队列为空: 系统空闲
    (errNotFound, none, sAfterPutback)

-- ============================================================================
-- 4. Block: 阻塞当前运行任务
-- ============================================================================

/-- **block**: 阻塞当前正在运行的任务。

    前置条件检查:
      1. 若 running = none (无运行任务) → errBadState
      2. 否则 → ok

    后置状态变化:
      - running := none                          -- 清空运行态
      - blocked := blocked ++ [running_id]        -- 加入阻塞集
      - ready / prio 不变

    注意: block 操作**不触发重调度** (schedule 是单独的事件)。
          这与 RTEMS 的 Generic_block 分解一致:
          Generic_block = Extract(从就绪移除) + 条件Schedule(若需要)

    RTEMS 对应:
      - schedulerpriority.c: _Scheduler_priority_Block(the_thread)
        → _Scheduler_Generic_block(Extract_body, Schedule_body)
      - schedulerimpl.h: _Scheduler_Generic_block(extract, schedule) 第 727-750 行:
        1. extract(the_thread)  -- 从就绪队列移除
        2. if executing || is_heir → schedule(true)  -- 强制重调度
      - 在 UEM 层, 我们只做"设为 blocked", 不包含 Extract 和 Schedule
        (它们是独立的 UEM 事件)

    RT1 定理 (Generic_block 分解律):
      block ≡ (extract from ready) ; (if was_running_or_heir then schedule else skip)

    model_check.py 对应:
      Model.block(self) 方法
-/
def block (s : State N) : Status × State N :=
  match s.running with
  | some id =>
    -- 成功: 设为阻塞
    (ok, { s with running := none, blocked := s.blocked ++ [id] })
  | none =>
    -- 错误: 无运行任务可阻塞
    (errBadState, s)

-- ============================================================================
-- 5. Unblock: 唤醒阻塞任务
-- ============================================================================

/-- **unblock**: 将一个阻塞任务唤醒回到就绪队列。

    参数:
      s: 当前状态
      task_id: 要唤醒的任务 ID

    前置条件检查 (按顺序):
      1. 若 task_id 不在 prio 中 → errNotFound (不存在此任务)
      2. 若 task_id 不在 blocked 中 → errBadState (不是阻塞态)
      3. 否则 → ok

    后置状态变化:
      - blocked := blocked.erase task_id     -- 从阻塞集移除
      - ready[p] := ready[p] ++ [task_id]     -- 追加到对应优先级队尾 (FIFO)
      - running / prio 不变

    注意: unblock **不自动触发抢占调度** (schedule 是独立事件)。
          但若新唤醒任务的优先级高于当前 running,
          下一次 schedule 会正确选中它 (SC3 抢占正确性)。

    RTEMS 对应:
      - schedulerpriorityunblock.c: _Scheduler_priority_Unblock(the_thread)
        L67-82:
        1. node ← get_node(the_thread)
        2. unmapped_priority ← Unmap_priority(node->Base.priority)
        3. if (node->Ready_queue != &Ready[unmapped_priority]) →
             Ready_queue_update(node, ...)  -- 优先级变更时更新指针
        4. _Ready_queue_enqueue(ready_queue, node)  -- 入队
        5. if (new_priority < _Scheduler_Map_priority(heir)) →
             _Scheduler_Update_heir(...)  -- 可能触发抢占
      - 在 UEM 层, 步骤 5 归属 schedule 事件

    RT5 定理 (Unblock 抢占条件):
      Unblock 后需抢占 ⇔ 新任务优先级 < 当前 heir 优先级

    model_check.py 对应:
      Model.unblock(self, task_id) 方法
-/
def unblock (s : State N) (task_id : TaskId) : Status × State N :=
  -- 检查 1: 任务是否存在
  match s.getPriority task_id with
  | none =>
    (errNotFound, s)
  | some p =>
    -- 检查 2: 是否处于阻塞态
    if task_id ∉ s.blocked then
      (errBadState, s)
    else
      -- 成功: 从 blocked 移除, 加入 ready[p] 队尾
      let newBlocked := s.blocked.erase task_id
      let newReady := fun q : Fin N =>
        if q == p then s.ready q ++ [task_id]
        else s.ready q
      (ok, { s with blocked := newBlocked, ready := newReady })

-- ============================================================================
-- 6. Yield: 让步 (同优先级 FIFO 重排)
-- ============================================================================

/-- **yield_op**: 当前运行任务放弃 CPU, 移到同优先级就绪队列队尾。

    前置条件检查:
      1. 若 running = none → errBadState (无运行任务可让步)
      2. 否则 → ok

    后置状态变化:
      - running := none                              -- 暂时清空
      - ready[p] := ready[p] ++ [running_id]          -- 移到同优先级队尾
      - 注意: running 变为 none! 下次 schedule 会重新选择
              (可能是同一个任务, 如果它是该优先级唯一的)

    直觉: Yield = "我暂时不跑了, 让同优先级的兄弟们先跑,
              我排到队尾等下一轮"。这保证了同优先级内的公平性 (弱公平 LV4)。

    RTEMS 对应:
      - schedulerpriorityyield.c: _Scheduler_priority_Yield(the_thread)
        → 提取节点 → 追加到同优先级链表尾部 → _Scheduler_schedule(...)

    SC4 定理 (Yield 重排不变性):
      Yield 不改变 running 的身份语义 (变为 none 后由 schedule 恢复),
      但改变了同优先级 FIFO 顺序。

    model_check.py 对应:
      Model 中无直接对应 (demo 未实现 yield),
      但语义是 clear + append + reschedule 的组合
-/
def yield_op (s : State N) : Status × State N :=
  match s.running with
  | some id =>
    match s.getPriority id with
    | some p =>
      -- 成功: 移到同优先级队尾, running 清空
      let newReady := fun q : Fin N =>
        if q == p then s.ready q ++ [id]
        else s.ready q
      (ok, { s with running := none, ready := newReady })
    | none => (errBadState, s)  -- 不应该发生
  | none =>
    -- 错误: 无运行任务可让步
    (errBadState, s)

-- ============================================================================
-- 7. UpdatePriority: 动态变更任务优先级
-- ============================================================================

/-- **update_priority**: 动态变更已存在任务的优先级。

    参数:
      s: 当前状态
      task_id: 目标任务 ID
      newPrio: 新优先级

    前置条件检查 (按顺序):
      1. 若 task_id 不在 prio 中 → errNotFound
      2. 若 newPrio 与原优先级相同 → ok (幂等, 状态不变)
      3. 否则 → ok, 执行迁移

    后置状态变化 (当优先级确实改变时):
      - prio: 更新 (id, oldP) → (id, newPrio)
      - 就绪队列迁移:
        - 若任务在 ready[oldP] 中 → 从 ready[oldP] 移除, 加入 ready[newPrio] 队尾
        - 若任务在 running 中 → 只更新 prio (不移队列, 下次 schedule 自动用新优先级)
        - 若任务在 blocked 中 → 只更新 prio (不移队列)
      - running / blocked 不变 (除非任务恰好在 ready 中)

    RTEMS 对应:
      - schedulerpriorityupdate.c: _Scheduler_priority_Update_priority(node, new_prio)
      - schedulerpriorityimpl.h: _Ready_queue_update (若优先级变了才更新链表指针)
      - schedulerimpl.h: _Scheduler_Update_priority (分发入口)

    SC5 定理 (Update_priority 队列迁移正确性):
      优先级变更后任务在新旧队列中的出现/消失是一致的。

    model_check.py 对应:
      Model 中无直接对应 (demo 未实现动态优先级变更)
-/
def update_priority (s : State N) (task_id : TaskId) (newPrio : Priority N) : Status × State N :=
  match s.getPriority task_id with
  | none =>
    -- 错误: 任务不存在
    (errNotFound, s)
  | some oldPrio =>
    if oldPrio == newPrio then
      -- 幂等: 优先级未变, 状态不变
      (ok, s)
    else
      -- 执行优先级变更
      -- 1. 更新 prio 映射
      let newPrioMap := s.prio.map (fun (id, p) =>
        if id == task_id then (id, newPrio) else (id, p))
      -- 2. 处理就绪队列迁移
      let inReadyOld := List.elem task_id (s.ready oldPrio)
      let newReady : Fin N → List TaskId :=
        if inReadyOld then
          fun q : Fin N =>
            let base := s.ready q
            let afterRemove := if q == oldPrio then base.erase task_id else base
            if q == newPrio then afterRemove ++ [task_id] else afterRemove
        else s.ready
      -- 3. running 和 blocked 不受影响
      --    (running 的任务优先级通过 prio 映射反映, 队列位置不变)
      (ok, { s with prio := newPrioMap, ready := newReady })

end Transitions
