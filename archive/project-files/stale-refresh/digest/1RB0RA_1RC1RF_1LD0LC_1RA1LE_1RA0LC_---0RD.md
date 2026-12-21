# 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD

summary: A bouncer whose right part is the word 1101 repeated, one more copy every sweep; it turns around at the left end on a short control word of blocks 110 and 100110 that keeps changing irregularly and grows very slowly; a block of 150 copies of 1101 stays frozen in between. Accelerated run: no halt in 5.54e13 steps.
family field: bouncer with a chaotic control word  group: G10
verdict: The question is open. The tape has three parts. On the left is a short control word, 50 to 115 cells long in the first 5&middot;108 steps. Next comes a block of about 150 copies of 1101 that has not changed since early in the run. On the right, copies of 1101 are added at a steady rate of one per sweep. The crossings of the right part are proved in Lean. The control word changes irregularly at each turn, and its dynamics are not understood, so the halting transition (F reading a 0) is not ruled out.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 5.54&middot;1013 steps (accelerated run, blocks of 4 and a back symbol) | [heuristic] Growth shape: exp/linear | [kernel] Crossing the right part | [heuristic] Three parts | [kernel] Crossing the right part | [heuristic] Three parts | [trusted] The control word never repeats | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The machine halts only when F reads a 0. F is entered from B on a 1, which happens at the turns on the control word. The control word evolves irregularly and has no known invariant. CTL (windows of 2 to 5 cells) and NGramCPS (widths 2 to 8, history, LRU) fail.
explainer sections: ['parts', 'control', 'shape', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=8 depth=23 compression=177.3 family=None depths=[0, 0, 0, 2, 57, 10, 7, 4, 0, 20605, 83449, 14351, 7338, 5409, 1013, 461, 339, 65, 29, 21, 7, 1, 0, 1]
auto-sweep.tsv: {'log10_steps': '9.082', 'macro_steps': '2338000', 'schedule': '8b3@0,12b3@817000,12b3:s@1493000,12b3@2171000', 'result': 'open', 'prev_accel_log10': '13.744', 'prev_deepest_claim_log10': '13.7'}
affine-sweep.tsv: {'K': '4', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.51', 'macro': '472000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.54', 'macro_2': '500000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '8344576', 'log10steps': '6.92', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '4b', 'sample': 'edge', 'macro': '3039232', 'log10steps': '8.8', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '4:1100', 'real': '0/1', 'flip1': '10/50', 'flip3': '30/50', 'unif': '50/50', 'iid': '0/50', 'markov': '1/50', 'lat1': '1/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '1/50', 'lat5': '1/50', 'lat6': '0/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '51200000', 'log10_steps_15s': '11.327', 'status_15s': 'open', 'K_240s': '4b', 'macro_240s': '806400000', 'log10_steps_240s': '13.744', 'status_240s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.651', 'nonzeros': '586', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '0', 'sweep_log10_30s': '7.83', 'w1_log10_5s': '7.83', 'w1_status': 'open', 'w2_log10_5s': '7.86', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
related same_table: 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE, 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC
mention FAMILIES.md: …| [`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`](1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/README.md) | open | Unknown | T39 (3) | F11 |  |…
mention followup/warm-history-ngram.md: …| 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE, 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD, 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC | `FAR` |…
mention followup/iterated-quick-sim.md: …| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | 10^10.82 (rleaccel.cpp, K 4) | 10^13.74 (K 4, back) |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
