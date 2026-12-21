# 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE

summary: Blocks of 1s with single holes; each round a pair of 0s sweeps the first block into 1 0 pairs, which return as gliders moving a hole 3 cells each. Rounds from an odd first block are proved in Lean; even ones run on through the hole. Accelerated run: no halt in 3.09e21 steps.
family field: hole-wandering solid block  group: G13
verdict: The question is open. Lean proves the whole round from an odd first block (lengths 4k+3 and 4k+5, any second block) and no halt in the first 107 steps. Rounds from an even first block sweep on through the hole into the next block and are not yet rules. All 669 round starts in 109 steps had single holes only.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [kernel] The pieces of a round | [kernel] Rounds from an odd first block | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 3.09&middot;1021 steps (accelerated run, blocks of 2 and a back symbol) | [trusted] Every round starts on single holes | [trusted] The odd rounds follow the formula | [trusted] A class of round starts that is nearly closed | [heuristic] Growth shape: power/power | [heuristic] No small automaton proof | [heuristic] Why the width grows like t1/3 | [open] Does it halt from blank tape?
open claim: Not known. The odd rounds are proved; an even first block makes the sweep pass through the hole into the next block, a case still to be written as rules. A proof needs those rounds too and an invariant (single holes at every round start) that all rounds keep.
explainer sections: ['round', 'even', 'growth', 'shape']

external: {"tracker": {"class": "Cubic Mess"}}
levgram: pass=False K=2 depth=12 compression=2.5 family=None depths=[0, 84, 73, 215, 274, 132, 89, 43, 26, 4, 4, 1, 1]
auto-sweep.tsv: {'log10_steps': '16.36', 'macro_steps': '9670000', 'schedule': '2b2@0,2b2:o@5255000,2b2:os@6958000,2b2@8913000', 'result': 'open', 'prev_deepest_claim_log10': '14.5'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '12.51', 'macro': '796000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '12.59', 'macro_2': '840000', 'status_2': '-'}
order-splits.tsv: {'K': '2', 'back': '0', 'log10_steps_without': '13.43', 'log10_steps_with_order_splits': '11.84'}
drain-jumps.tsv: {'K': '2', 'back': '0', 'log10_steps_g_30s': '11.7', 'log10_steps_j_30s': '13.6', 'drain_jumps': '15272', 'cycles_in_them': '47128053'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '508928', 'log10steps': '7.13', 'candidate_proofs': '3571', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2b2', 'sample': 'edge', 'macro': '4990976', 'log10steps': '15.51', 'candidate_proofs': '660', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '3/50', 'flip3': '1/50', 'unif': '50/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '46/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,3,5 never halt (lat1 92%); blocklang: iid and markov block resamples never halt (unif 100%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '68600000', 'log10_steps_15s': '18.941', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.241', 'nonzeros': '3_887', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '5', 'out_of_time': '7', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '14.17', 'w1_log10_5s': '12.98', 'w1_status': 'open', 'w2_log10_5s': '13.02', 'w2_status': 'open'}
drain-jumps-runlengths.tsv: {'K': '2', 'back': '0', 'macro': '3672000', 'log10_steps': '11.7', 'order_jumps': '2976997', 'back_to_back_runs': '4162', 'mean_run': '715.28', 'max_run': '3122', 'share_of_macro_in_order_jumps': '0.811', 'share_in_runs_ge4': '1.000', 'runs_of_doubling_rules': '0'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"L": {"side": "L", "q": "E", "M": "1", "E": "00", "D1": "11", "q2": "F", "M2": "0", "F": "10", "D0": "10", "cnt": 39769, "nmax": 200}}, "family": "F10"}
mention EQUIVALENCES.md: …| F | `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE` | `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` | fail at 44 (AB) | 1 |…
mention FAMILIES.md: …| [`1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`](1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE/README.md) | open | Cubic Mess | - | F10 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
