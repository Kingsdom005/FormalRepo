-- ============================================================================
-- Expert/src/UEM.lean
-- 主入口: 导入全部模块, #check 所有定理, 汇总证明统计
-- ============================================================================
--
-- 本文件是整个形式化验证体系的入口点:
--   1. 导入所有子模块 (Core / Transitions / Proofs / Refinement / Evaluation)
--   2. #check 全部定理 (确保类型正确)
--   3. 输出证明统计 (按类别计数)
--   4. 提供 #eval 运行时校验入口
--
-- 用法:
--   lake build          -- 编译检查全部代码
--   #eval evalDemo      -- 运行 20 步演示轨迹
--   #eval evalBoundary  -- 运行 50 步压力测试
-- ============================================================================

-- ============================================================================
-- 导入所有模块
-- ============================================================================

-- Layer 2: UEM 抽象层 + 定理证明
import UEM.Core.uem_types              -- 类型定义 (State N/Event N/Status/Priority N)
import UEM.Core.uem_invariants         -- 不变量 I1-I10 + Valid 谓词
import UEM.Core.uem_events             -- 事件分发器 + 轨迹生成
import UEM.Transitions.uem_transitions  -- 6 个可计算迁移函数
import UEM.Proofs.uem_theorems         -- 43 条抽象层定理

-- Layer 1: RTEMS 具体层 + 精化
import UEM.Refinement.rtems_types       -- BitmapState / ChainState / ConcreteState N
import UEM.Refinement.rtems_mapping     -- 抽象关系 R (R1-R5)
import UEM.Refinement.rtems_refinement  -- 精化定理 R6-R11 + RT1-RT6

-- Layer 3: 运行时校验
import UEM.Evaluation.uem_eval           -- #eval 轨迹执行与检查

-- ============================================================================
-- 定理汇总 (#check 确保类型正确)
-- ============================================================================

namespace UEM.Summary

open UEM.State UEM.Event UEM.Status Transitions Mapping Theorems Evaluation

-- ---------------------------------------------------------------------------
-- A 类: 出错不变性 (6 条) — SF4 推论
-- ---------------------------------------------------------------------------
#check create_noop_on_err           -- create 出错不变
#check schedule_noop_on_err         -- schedule 出错不变
#check block_noop_on_err             -- block 出错不变
#check unblock_noop_on_err           -- unblock 出错不变
#check yield_noop_on_err             -- yield 出错不变
#check update_priority_noop_on_err   -- update_priority 出错不变

-- ---------------------------------------------------------------------------
-- B 类: 成功保持 Valid (6 条) — CP1 实例
-- ---------------------------------------------------------------------------
#check create_ok_preserves           -- create 保持 Valid
#check schedule_ok_preserves         -- schedule 保持 Valid
#check block_ok_preserves            -- block 保持 Valid
#check unblock_ok_preserves          -- unblock 保持 Valid
#check yield_ok_preserves            -- yield 保持 Valid
#check update_priority_ok_preserves  -- update_priority 保持 Valid

-- ---------------------------------------------------------------------------
-- C 类: 调度正确性 (8 条) — SC1-SC8
-- ---------------------------------------------------------------------------
#check findHighest_mem               -- SC1: 最高优先级选中
#check schedule_selects_highest_prio -- SC2: schedule 选最高优先级
#check schedule_fifo_ordering        -- SC3: 同优先级 FIFO
#check unblock_preemption_correct    -- SC4: Unblock 抢占正确性
#check yield_preserves_running_reorders_fifo  -- SC5: Yield FIFO 重排
#check update_priority_migrates_queue        -- SC6: 队列迁移正确性
#check schedule_monotonicity                  -- SC7: 调度单调性
#check schedule_atomic_putback_first          -- SC8: Schedule 原子性

-- ---------------------------------------------------------------------------
-- D 类: 安全性属性 (6 条) — SF1-SF6
-- ---------------------------------------------------------------------------
#check running_at_most_one                    -- SF1: Running 唯一
#check three_way_partition_exhaustive          -- SF2: 三态分割完备
#check bounded_total_tasks                     -- SF3: 有界性
#check error_operations_idempotent             -- SF4: 错误幂等
#check priorities_legal                        -- SF5: 优先级合法
#check no_ghost_tasks                          -- SF6: 无幽灵任务

-- ---------------------------------------------------------------------------
-- E 类: 状态机性质 (5 条) — SM1-SM5
-- ---------------------------------------------------------------------------
#check well_formed_finite_change               -- SM1: 良构性
#check deterministic_transition                -- SM2: 确定性
#check total_event_handling                    -- SM3: 完备性
#check error_idempotence                       -- SM4: 幂等性
#check state_transition_legality               -- SM5: 合法转换

-- ---------------------------------------------------------------------------
-- F 类: 活性属性 (4 条) — LV1-LV4
-- ---------------------------------------------------------------------------
#check schedule_reachability                   -- LV1: 调度可达
#check unblock_liveness                       -- LV2: 非阻塞
#check no_deadlock_scheduling_subsystem        -- LV3: 无死锁
#check weak_fairness_fifo                      -- LV4: 弱公平

-- ---------------------------------------------------------------------------
-- G 类: 组合归纳 (4 条) — CP1, CP3-CP5
-- ---------------------------------------------------------------------------
#check invariant_induction_prop                -- CP1 定义: 不变量归纳性
#check reachable_valid                         -- CP3: 可达状态有效
#check trace_equivalence                       -- CP4: 轨迹等价
#check transitive_closure_preserves_prop        -- CP5: 传递闭包保持

-- ---------------------------------------------------------------------------
-- H 类: 前向仿真命题
-- ---------------------------------------------------------------------------
#check abstract_forward_simulation              -- 抽象层前向仿真定义

-- ---------------------------------------------------------------------------
-- R 类: 精化定理 (6 条) — R6-R11
-- ---------------------------------------------------------------------------
#check schedule_refinement                    -- R6: Schedule 精化
#check block_refinement                        -- R7: Block 精化
#check unblock_refinement                      -- R8: Unblock 精化
#check yield_refinement                        -- R9: Yield 精化
#check update_priority_refinement              -- R10: UpdatePriority 精化
#check create_refinement                        -- R11: Create 精化

-- ---------------------------------------------------------------------------
-- RT 类: RTEMS 特有性质 (6 条) — RT1-RT6
-- ---------------------------------------------------------------------------
#check generic_block_decomposition_prop        -- RT1: Generic_block 分解
#check update_heir_semantics_prop              -- RT2: Update_heir 语义
#check critical_section_atomicity_prop         -- RT3: 临界区原子性
#check priority_bijection_prop                 -- RT4: 优先级双射
#check unblock_preemption_condition_prop       -- RT5: Unblock 抢占条件
#check enqueue_fifo_correspondence_prop        -- RT6: Enqueue-FIFO 对应

-- ---------------------------------------------------------------------------
-- 映射层定理
-- ---------------------------------------------------------------------------
#check relate_state_implies_abstract_valid     -- R→Valid 保持
#check relate_state_well_formed                -- R 良构性

-- ---------------------------------------------------------------------------
-- 不变量定理
-- ---------------------------------------------------------------------------
#check UEM.Valid.init_valid                   -- CP2: 初始状态有效

end UEM.Summary

-- ============================================================================
-- 证明统计输出
-- ============================================================================

/-- **theoremCount**: 各类别定理数量统计。 -/
def theoremCount : String :=
  s!"╔══════════════════════════════════════════════════════════╗
║           Expert 形式化验证体系 — 定理统计              ║
╠══════════════════════════════════════════════════════════╣
║  类别              数量  说明                            ║
╠══════════════════════════════════════════════════════════╣
║  A. 出错不变性       6   SF4 推论: 错误操作不改变状态      ║
║  B. 成功保持 Valid   6   CP1 实例: 每步保持 I1-I10        ║
║  C. 调度正确性       8   SC1-SC8: 最高优/FIFO/抢占/...    ║
║  D. 安全性属性       6   SF1-SF6: 唯一/分割/有界/幂等      ║
║  E. 状态机性质       5   SM1-SM5: 良构/确定/完备/幂等/合法 ║
║  F. 活性属性         4   LV1-LV4: 可达/非阻塞/无死锁/公平  ║
║  G. 组合归纳         4   CP1,CP3-CP5: 归纳/可达/等价/闭包  ║
║  H. 前向仿真命题     1   forward_simulation 定义           ║
║  R. 精化定理         6   R6-R11: 6 个操作的前向仿真          ║
║  RT.RTEMS 特有性质   6   RT1-RT6: 分解/语义/原子/双射/抢占  ║
║  ─────────────────────────────────────────────────────── ║
║  映射层定理         2   relate_state → Valid / well-formed ║
║  不变量基           1   init_valid (CP2)                  ║
╠══════════════════════════════════════════════════════════╣
║  合计              ~55  条定理                           ║
╚══════════════════════════════════════════════════════════╝"

-- ============================================================================
-- #eval 入口
-- ============================================================================

/-- **mainEval**: 主运行时校验入口, 执行 demoEvents 并输出结果。

    用法: #eval mainEval
-/
def mainEval : String := evalDemo

/-- **boundaryEval**: 边界压力测试入口。

    用法: #eval boundaryEval
-/
def boundaryEval : String := evalBoundary

/-- **randomEval**: 随机轨迹校验入口 (seed=42, 100 步)。

    用法: #eval randomEval
-/
def randomEval : String := evalRandom 42u32 100

end UEM
