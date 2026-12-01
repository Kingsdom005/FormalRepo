# MiniC refinement slice — measured results

All numbers below were measured on the checked Lean development in `src/LARTS/MiniC.lean`.
Environment: Lean 4.3.0 (commit 8e5cf6466061), Linux shell on Windows host,
13th Gen Intel(R) Core(TM) i9-13900HX.  Build tool: Lake 5.0.0.

## Lemmas (names used in the paper)

| Lemma | Role | Line in MiniC.lean |
|---|---|---|
| `csend_step_simulates` | successful concrete step has an abstract successor (Eq. refine-send) | 65 |
| `csend_reject_no_successor` | rejected step has no successor on either side | 102 |
| `csend_trace_lifts` | finite MiniC traces lift to well-formed abstract traces | 148 |

File length: `wc -l src/LARTS/MiniC.lean` = 230 lines.
This comprises the concrete state and step definition (lines 27--53), the
correspondence `R_C` (lines 54--62), the three lemmas and their proofs
(lines 65--175), and executable trace-replay helpers (lines 177--229).

Theorem count: Lean core grew from 23 to 26 theorems (three added here).
`grep -rn "sorry\|axiom\|admitted" src/` returns no matches.

## Checking time

| Measurement | Runs (ms) | Median |
|---|---|---|
| Full project, cold (`lake clean` then `lake build`) | 6947, 7007, 6945 | ~6.95 s |
| Full project, hot (`lake build`, up to date) | 634, 611, 624 | ~624 ms |
| `MiniC.lean` alone (dependencies cached) | 1924, 1874, 2014, 1909, 1901 | ~1.90 s |

The incremental cost of re-checking the refinement slice alone is the relevant
figure for repeated verification; the cold build figure establishes reproducibility.

## Mutation testing (negative controls)

Three mutants of `step_send` were compiled; each must be rejected by the lemmas.

| Mutant | Change | Result |
|---|---|---|
| M1 | drop the queue-capacity conjunct from `CGuard` | rejected (6 errors) |
| M2 | drop the transfer-credit conjunct from `CGuard` | rejected (8 errors) |
| M3 | make the rejected branch mutate the budget field | rejected (1 error) |

All 3/3 mutants rejected; baseline still compiles.  Script: `scripts/mutation_test.js`.

## Trace replay (`#eval`)

Matched abstract/concrete initial states are built by `mkScenario`.  Flags are
the second component of `cstep`.

| Trace | Flags | Interpretation |
|---|---|---|
| 4 sends into a channel of capacity 4, then one more | `[true,true,true,true,false]` | 4 successes, 5th rejected by full queue |
| send a slot twice | `[true,false]` | second send rejected by ownership |
| 2 sends with transfer credit 1 | `[true,false]` | second rejected by exhausted credit |

These are reproducible via `lake build` (the `#eval` lines print on stdout).

## Scope boundary

Only bounded channel transfer (BCT) is discharged.  The other thirteen event
classes, weak-memory behaviour and DMA remain under the conditional simulation
obligation.  This is a closed implementation slice, not a verified kernel.
