# 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE

summary: The tape is a row of blocks of 10s; every sweep adds one 1 to the last block (a sweep counter n) and makes one small change further left whose place is set by the binary digits of n, like a binary counter whose digits are pairs of blocks; open. Accelerated run: no halt in 2.08e13 steps.
family field: binary counter of block pairs (sweep counter)  group: G05
verdict: The question is open. The machine is a sweep counter: each sweep adds a 1 to the youngest block and moves a one or two 1s between older blocks at a place fixed by the binary digits of the sweep number. Lean proves ten whole-sweep rules for every block length (the generic parity patterns), and that the run from blank tape reaches such a sweep; the C simulator finds no halt in the first 1.03&middot;1011 steps (226,517 sweeps).
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] Ten whole-sweep rules | [native] From blank tape to a generic sweep | [trusted] No halt in the first 1.03&middot;1011 steps | [trusted] No halt in the first 2.08&middot;1013 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] The sweep number is a binary counter | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [kernel] Halts together with 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE, given one condition | [trusted] Related holdouts
open claim: The only halting transition is D reading 1: the left-moving head (C, D, E, B rotating over the 10s) meeting two adjacent 1s. None of the generic sweep rules does that; whether a sweep over short blocks (counts below 4, the empty blocks that sometimes appear) or the arrival of a carry at the left end can do it is not settled.
explainer sections: ['shape', 'tape', 'sweep', 'counter', 'halt', 'proved', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=4 depth=60 compression=15.4 family=None depths=[0, 11, 26, 17, 2, 2, 2, 7396, 9235, 7385, 3699, 3695, 4618, 1853, 2771, 3695, 3809, 2656, 1329, 521, 787, 462, 379, 1075, 1209, 719, 245, 241, 219, 261, 219, 158, 64, 54, 53, 51, 54, 59, 41, 21, 16, 20, 20, 11, 11, 7, 4, 4, 3, 4, 2, 5, 5, 2, 2, 1, 0, 3, 1, 1, 1]
auto-sweep.tsv: {'log10_steps': '9.022', 'macro_steps': '1897000', 'schedule': '8b3@0,12b2@1141000,12b2:s@1544000', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '3b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.67', 'macro': '1394000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.66', 'macro_2': '1360000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '12658688', 'log10steps': '7.1', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '2864128', 'log10steps': '8.33', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '2:01', 'right_seg': '2:01', 'real': '0/1', 'flip1': '13/50', 'flip3': '19/50', 'unif': '50/50', 'iid': '50/50', 'markov': '0/50', 'lat1': '50/50', 'lat2': '50/50', 'lat3': '47/50', 'lat4': '49/50', 'lat5': '41/50', 'lat6': '47/50', 'raw_signals': 'order: markov never halts but iid does (100%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '52600000', 'log10_steps_15s': '11.321', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.265', 'nonzeros': '838', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '11', 'out_of_time': '1', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '3', 'sweep_back': '1', 'sweep_log10_30s': '7.24', 'w1_log10_5s': '6.80', 'w1_status': 'open', 'w2_log10_5s': '6.79', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
related same_table: 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE
mention EQUIVALENCES.md: …| 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE / 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE (F11) | `01010101` in the background, about 440 cells from the right end | 210,678 | one block of the second machine's sweep counter is 4 longer (same parity) |…
mention FAMILIES.md: …| [`1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`](1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/README.md) | open | Unknown | T58 (2) | F11 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
