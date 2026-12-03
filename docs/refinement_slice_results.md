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

Theorem count: Lean core grew from 23 to 26 theorems (three added here), then to
31 after the fault-shape negatives below (five added).
`grep -rn "sorry\|axiom\|admitted" src/` returns no matches.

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
Lean total: 1116 lines across `lakefile.lean`, `src/LARTS.lean` and `src/LARTS/*.lean`.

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
