-- ============================================================================
-- Expert: 基于 RTEMS DPS 调度器的 UEM 形式化验证体系
-- Lake 构建配置 (兼容 Lean 4.3.0 的 Lake DSL 语法)
-- ============================================================================
--
-- 本项目使用 Lean 4 对 RTEMS 微内核的确定性优先级调度器 (DPS)
-- 进行完整的 UEM (统一执行模型) 形式化验证。
--
-- 架构:
--   Layer 1 (Refinement/): RTEMS 具体层 (位图 + 链表 + 精化定理)
--   Layer 2 (Core/ + Proofs/): UEM 抽象层 (类型 + 不变量 + 迁移 + 定理)
--   Layer 3 (Evaluation/): 运行时校验 (#eval 轨迹执行)
--
-- 依赖: 纯 Lean 4 标准库, 无 Mathlib
-- ============================================================================

import Lake
open Lake DSL

package FormalRepo where

@[default_target]
lean_lib LARTS where
  srcDir := "src"
  roots := #[`LARTS]
