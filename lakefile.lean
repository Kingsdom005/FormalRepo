-- ============================================================================
-- PACT: Protection-Aware Contracted Transition model
-- Lean 4.3 Lake build configuration
-- ============================================================================
--
-- The checked development is split into two layers:
--   src/PACT.lean          public root importing every checked module
--   src/PACT/*.lean        abstract core, executable semantics, proofs,
--                          concrete subsystem models and bounded exploration
--
-- Dependencies: Lean 4 standard library only; no Mathlib, no external tactic
-- packages, and no admitted proofs.
-- ============================================================================

import Lake
open Lake DSL

package FormalRepo where

@[default_target]
lean_lib PACT where
  srcDir := "src"
  roots := #[`PACT]
