-- ============================================================================
-- Expert/Evaluation/uem_eval.lean
-- 运行时校验 (#eval)
-- ============================================================================
--
-- 提供 #eval 可执行的轨迹校验功能:
--   1. validb: 可计算版不变量检查 (Bool)
--   2. runStep: 单步事件执行器
--   3. runTrace: 全轨迹执行 + 逐步检查
--   4. demoEvents: 20 步演示轨迹 (覆盖全部 6 种事件)
--   5. boundaryEvents: 50 步边界压力测试
--   6. #eval 输出 PASS/FAIL 结果
--
-- 对应论文 §5 "验证与评估"
-- ============================================================================

import UEM.Core.uem_types
import UEM.Core.uem_invariants
import UEM.Core.uem_events
import UEM.Transitions.uem_transitions

namespace UEM.Evaluation

variable {N : Nat}
variable {M : Nat}

open UEM.State UEM.Event UEM.Status Transitions UEM.Valid

-- ============================================================================
-- 单步执行器
-- ============================================================================

/-- **runStep**: 执行单个事件并返回结果字符串 (用于日志输出)。

    格式:
      "--- step N | event ---\n  rc: model=X  [OK/ERR]\n  snapshot: {...}"
-/
def runStep (s : State N) (stepNum : Nat) (e : Event N) : String × Status × State N :=
  let (rc, sel, s') := match e with
    | create id p =>
      let (r, s'') := Transitions.create s id p
      (r, none, s'')
    | schedule =>
      let (r, sel', s'') := Transitions.schedule s
      (r, sel', s'')
    | block =>
      let (r, s'') := Transitions.block s
      (r, none, s'')
    | unblock id =>
      let (r, s'') := Transitions.unblock s id
      (r, none, s'')
    | yield_op =>
      let (r, s'') := Transitions.yield_op s
      (r, none, s'')
    | updatePriority id p =>
      let (r, s'') := Transitions.update_priority s id p
      (r, none, s'')

  let header := s!"--- step {stepNum} | {e.eventDetail} ---"
  let rcLine := s!"  rc: model={rc.toNat} [{'{'if rc.isSuccess then "OK" else rc.toString'}}]"
  let selLine := match sel with
    | some id => s!"  selected: model={id}"
    | none => ""
  let snapLine := s!"  Model-snapshot: {s'.snapshotJson}"
  let validCheck := validb s'
  let validLine := s!"  Valid: {'['}{if validCheck then "OK" else "FAIL"}{']'}"

  let fullOutput := header ++ "\n" ++ rcLine ++
    (if selLine.nonempty then "\n" ++ selLine else "") ++
    "\n" ++ snapLine ++ "\n" ++ validLine ++ "\n"

  (fullOutput, rc, s')

-- ============================================================================
-- 全轨迹执行
-- ============================================================================

/-- **runTrace**: 执行完整的事件轨迹, 逐步检查不变量。

    参数:
      s: 初始状态
      events: 事件列表
      verbose: 是否输出每步详情

    返回:
      (全部日志文本, 最终状态, 是否全部通过)

    若任何一步 validb 返回 false, 标记 FAIL 但继续执行完剩余步骤。
-/
def runTrace (s : State N) (events : List Event N) (verbose := true) : String × State N × Bool :=
  let initAcc := (s, "", true, 1 : Nat)
  let (finalS, allLogs, allPass, _) :=
    events.foldl (fun acc e =>
      let (curS, logs, pass, stepNum) := acc
      let (log, rc, newS) := runStep curS stepNum e
      let v := validb newS
      let warn := if !v && verbose then s!"  ⚠ 不变量检查失败于 step {stepNum}\n" else ""
      let newLogs := if verbose then logs ++ log ++ "\n" ++ warn else logs
      (newS, newLogs, pass && v, stepNum + 1)) initAcc
  -- 汇总
  let summary := if allPass
    then s!"\n{'=' * 60}\nUEM 不变量运行时校验: PASS ({events.length} steps)\n{'=' * 60}"
    else s!"\n{'=' * 60}\nUEM 不变量运行时校验: FAIL (某步不变量违反)\n{'=' * 60}"

  (allLogs ++ summary, finalS, allPass)

-- ============================================================================
-- 预定义测试
-- ============================================================================

/-- **evalDemo**: 执行 demoEvents (20 步) 并返回结果。-

    用于 `#eval evalDemo` 快速验证。
-/
def evalDemo : String :=
  let (logs, _, pass) := runTrace State.init demoEvents
  logs

/-- **evalBoundary**: 执行 boundaryEvents (50 步压力测试) 并返回结果。-
-/
def evalBoundary : String :=
  let (logs, _, pass) := runTrace State.init boundaryEvents
  logs

/-- **evalRandom**: 使用指定种子生成并执行随机轨迹。-

    用于验证随机轨迹下的不变量保持。
-/
def evalRandom (seed : UInt32) (steps : Nat := 100) : String :=
  let trace := generateTrace seed steps
  let header := s!"# 随机轨迹测试 seed={seed} steps={steps}\n\n"
  let (logs, _, pass) := runTrace State.init trace
  header ++ logs

-- ============================================================================
-- 统计信息
-- ============================================================================

/-- **traceStats**: 分析轨迹的事件分布和返回码统计。-
-/
def traceStats (events : List Event N) : String :=
  let initAcc := (([0, 0, 0, 0, 0, 0] : List Nat), 0, 0, State.init)
  let (counts, okCount, errCount, s) :=
    events.foldl (fun acc e =>
      let (cs, okC, errC, st) := acc
      let (rc, _, s') := runStep st 0 e  -- stepNum 不重要
      let cs' := match e with
        | create _ _ => cs.set 0 (cs.get! 0 + 1)
        | schedule => cs.set 1 (cs.get! 1 + 1)
        | block => cs.set 2 (cs.get! 2 + 1)
        | unblock _ => cs.set 3 (cs.get! 3 + 1)
        | yield_op => cs.set 4 (cs.get! 4 + 1)
        | updatePriority _ _ => cs.set 5 (cs.get! 5 + 1)
      let (okC', errC') := if rc.isSuccess then (okC + 1, errC) else (okC, errC + 1)
      (cs', okC', errC', s')) initAcc
  s!"轨迹统计 (共 {events.length} 步):
  Create: {counts.get! 0}, Schedule: {counts.get! 1}, Block: {counts.get! 2},
  Unblock: {counts.get! 3}, Yield: {counts.get! 4}, UpdatePriority: {counts.get! 5}
  成功: {okCount}, 失败: {errCount}
  最终任务数: {s.taskCount}, Running: {s.running}, Ready: {s.readyIds.length}, Blocked: {s.blocked.length}"

end Evaluation
