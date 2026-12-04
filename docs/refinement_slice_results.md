# MiniC refinement slice — measured results

All numbers below were measured on the checked Lean development in `src/LARTS/MiniC.lean`.
Environment: Lean 4.3.0 (commit 8e5cf6466061), Linux shell on Windows host,
13th Gen Intel(R) Core(TM) i9-13900HX.  Build tool: Lake 5.0.0.

## Lemmas (names used in the paper)

| Lemma | Role | Line in MiniC.lean |
|---|---|---|
| `csend_step_simulates` | successful concrete step has an abstract successor (Eq. refine-send) | 75 |
| `csend_reject_no_successor` | rejected step has no successor on either side | 112 |
| `cmap_step_simulates` | private mapping of a free page simulates `mapPrivate` | 156 |
| `cmap_reject_no_successor` | rejected mapping has no successor on either side | 178 |
| `cdestroy_step_simulates` | destruction simulates the abstract destroy rule | 216 |
| `cdestroy_reclaims` | concrete destruction clears pages, slots, threads, queue and budget | 241 |
| `csend_trace_lifts` | finite send-only traces lift to well-formed abstract traces | 284 |
| `mixed_trace_lifts` | finite mixed send/map/destroy traces lift to well-formed abstract traces | 347 |

File length: `wc -l src/LARTS/MiniC.lean` = 491 lines (was 230 for the BCT-only slice).
The extension adds `pages` and `threads` to `CState`, two guarded `mapPrivate`
lemmas, two destruction lemmas, and a mixed-trace lifting theorem.  All original
BCT lemma names and statements are preserved.

Theorem count: Lean core grew from 23 to 26 theorems (three added here), then to
31 after the fault-shape negatives, then to **36** after the five refinement
lemmas above.  `grep -rn "sorry\|axiom\|admitted" src/` returns no matches.
Lean total: **1377 lines** across `lakefile.lean`, `src/LARTS.lean` and
`src/LARTS/*.lean` (1352 under `src/`).

## Fault-shape negatives (`src/LARTS/Faults.lean`)

Machine-checked negative controls against three publicly reported isolation
fault shapes.  No vendor kernel is modelled: each theorem abstracts one
published root cause to a guard bypass and shows the correct PACT rule rejects
the input the faulty implementation admitted.

| Theorem | Fault shape | Source | Invariant |
|---|---|---|---|
| `inverted_accepts_kernel_page` | inverted permission check | Zephyr CVE-2026-87041 | I$_3$ |
| `inverted_yields_user_visible_kernel_page` | kernel page mapped user-visible | Zephyr CVE-2026-87041 | I$_3$ |
| `forged_owner_rejected` | forged object ownership | ThreadX KOM, USENIX Security 2025 | I$_4$ |
| `nonfree_map_rejected` | map non-free page | Tock isolation bugs, SOSP 2025 | I$_2$, I$_3$ |
| `foreign_page_map_rejected` | map page owned by another domain | Tock isolation bugs, SOSP 2025 | I$_2$, I$_3$ |

File length: 74 lines, 5 theorems.  Full `lake build` passes with these included.

## Checking time

| Measurement | Runs (ms) | Median |
|---|---|---|
| Full project, cold (`lake clean` then `lake build`) | 7154, 7204, 7186 | ~7.19 s |
| Full project, hot (`lake build`, up to date) | 606, 599, 593 | ~599 ms |
| `MiniC.lean` alone (dependencies cached) | 2265, 2223, 2228, 2344, 2195 | ~2.23 s |

The incremental cost of re-checking the refinement slice alone is the relevant
figure for repeated verification; the cold build figure establishes reproducibility.

## Mutation testing (negative controls)

Three mutants of `step_send` were compiled; each must be rejected by the lemmas.

| Mutant | Change | Result |
|---|---|---|
| M1 | drop the queue-capacity conjunct from `CGuard` | rejected (6 errors) |
| M2 | drop the transfer-credit conjunct from `CGuard` | rejected (8 errors) |
| M3 | make the rejected branch mutate the budget field | rejected (2 errors) |

All 3/3 mutants rejected; baseline still compiles.  Script: `scripts/mutation_test.js`.

## Trace replay (`#eval`)

Matched abstract/concrete initial states are built by `mkScenario`.  Flags are
the second component of `cstep` (or `stepC` for mixed traces).

| Trace | Flags | Interpretation |
|---|---|---|
| 4 sends into a channel of capacity 4, then one more | `[true,true,true,true,false]` | 4 successes, 5th rejected by full queue |
| send a slot twice | `[true,false]` | second send rejected by ownership |
| 2 sends with transfer credit 1 | `[true,false]` | second rejected by exhausted credit |
| map a free page, map it again, destroy the domain | `[true,false,true]` | duplicate mapping rejected, reclamation accepted |
| one successful send, then destroy the sender | `[true,true]` | mixed send/reclamation path |

These are reproducible via `lake build` (the `#eval` lines print on stdout).

## Scope boundary

Three of six isolation concerns are now discharged: bounded channel transfer,
private mapping at admission/load, and domain reclamation.  The remaining
eleven event classes, weak-memory behaviour and DMA stay under the conditional
simulation obligation.  This is a set of closed implementation slices, not a
verified kernel.
