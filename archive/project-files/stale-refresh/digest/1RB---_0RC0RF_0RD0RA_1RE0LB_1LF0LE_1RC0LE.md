# 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE

summary: A bouncer whose first block grows by one cell per sweep; behind it a region of defects in the 1010... background, moved one cell at a time by a zig-zagging head, grows about logarithmically and looks irregular. Accelerated run: no halt in 5.18e13 steps.
family field:   group: bouncer with an irregular defect region
verdict: The question is open. Each sweep of the head lengthens a block of the background 1010&hellip; at the left end by one cell; behind it, a slowly growing region of defects is rearranged a cell at a time, and nobody has found the rule it follows.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 5.18&middot;1013 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] Growth shape: fixed/sqrt | [trusted] A growing block and a slowly growing defect field | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [kernel] Halts together with 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE, given one condition | [trusted] Related holdouts
open claim: Not known. The decider pipeline of bbchallenge left it open; no proof either way is recorded here yet.
explainer sections: ['defects', 'shape', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=4 depth=60 compression=15.5 family=None depths=[0, 11, 27, 18, 2, 3, 2, 7332, 9155, 7321, 3667, 3663, 4578, 1837, 2747, 3663, 3776, 2633, 1318, 517, 780, 459, 375, 1067, 1199, 710, 242, 237, 219, 260, 216, 158, 63, 53, 53, 51, 53, 58, 40, 21, 16, 20, 20, 11, 11, 7, 4, 4, 3, 4, 2, 5, 5, 2, 2, 1, 0, 3, 1, 1, 1]
auto-sweep.tsv: {'log10_steps': '9.093', 'macro_steps': '2050000', 'schedule': '8b2@0,12b3@1154000,12b3:s@1596000', 'result': 'open', 'prev_accel_log10': '13.715', 'prev_deepest_claim_log10': '13.7'}
affine-sweep.tsv: {'K': '5b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.86', 'macro': '1300000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.81', 'macro_2': '1142000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '12120064', 'log10steps': '7.08', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '6b', 'sample': 'edge', 'macro': '1854464', 'log10steps': '8.54', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '2:10', 'right_seg': '2:10', 'real': '0/1', 'flip1': '19/50', 'flip3': '31/50', 'unif': '50/50', 'iid': '50/50', 'markov': '2/50', 'lat1': '50/50', 'lat2': '50/50', 'lat3': '48/50', 'lat4': '50/50', 'lat5': '46/50', 'lat6': '50/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '47400000', 'log10_steps_15s': '11.227', 'status_15s': 'open', 'K_240s': '6b', 'macro_240s': '962800000', 'log10_steps_240s': '13.716', 'status_240s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.525', 'nonzeros': '800', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '11', 'out_of_time': '1', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '5', 'sweep_back': '1', 'sweep_log10_30s': '7.37', 'w1_log10_5s': '6.96', 'w1_status': 'open', 'w2_log10_5s': '7.00', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
related same_table: 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE
mention EQUIVALENCES.md: …| 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE / 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE (F11) | `01010101` in the background, about 440 cells from the right end | 210,678 | one block of the second machine's sweep counter is 4 longer (same parity) |…
mention FAMILIES.md: …| [`1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`](1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/README.md) | open | Unknown | T58 (2) | F11 |  |…
mention followup/iterated-quick-sim.md: …| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | 10^10.62 (rleaccel.cpp, K 4) | 10^13.71 (K 6, back) |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
