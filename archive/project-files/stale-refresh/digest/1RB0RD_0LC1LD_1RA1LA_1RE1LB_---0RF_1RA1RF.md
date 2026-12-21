# 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF

summary: The head sweeps the whole tape back and forth; the tape is an irregular word of short blocks of 1s separated by single 0s, rewritten at both ends, and it grows like the square root of the step count.
family field: two-ended sweeper over an irregular block word  group: G13
verdict: The question is open. Lean proves no halt in the first 107 steps, the C simulator none in 1.5&middot;1011. The macro structure described below is observed in the simulation, not proved.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.5&middot;1011 steps | [heuristic] Growth shape: fixed/linear | [heuristic] Full sweeps | [heuristic] Square-root growth | [kernel] Shift rules, for every n | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. No macro rule has been proved for this machine yet; see the README's Later section for the next steps.
explainer sections: ['what', 'halt', 'phase2', 'shape']

external: {"tracker": {"class": "Spaghetti"}, "dm_stack": {"pr": 55, "commit": "2728c37", "date": "2 December 2026", "path": "Accelerations/StackReduction/M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "0190be4", "date": "3 December 2026", "identical": true}}}
levgram: pass=False K=1 depth=63 compression=2.6 family=None depths=[0, 1906, 1, 1, 0, 546, 1622, 22, 1, 236, 1, 16, 0, 113, 0, 358, 0, 101, 0, 246, 1, 57, 1, 72, 0, 42, 0, 90, 0, 66, 0, 66, 1, 64, 0, 61, 1, 34, 1, 55, 0, 43, 0, 38, 1, 26, 0, 28, 0, 32, 0, 25, 0, 25, 0, 29, 0, 23, 1, 31, 0, 24, 0, 16]
auto-sweep.tsv: {'log10_steps': '7.75', 'macro_steps': '2108000', 'schedule': '8b2@0,10b@712000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.85', 'macro': '556000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.81', 'macro_2': '514000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '1274880', 'log10steps': '6.18', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '3237888', 'log10steps': '6.89', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '505', 'N': '7650750', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '1/50', 'flip3': '4/50', 'unif': '50/50', 'iid': '25/50', 'markov': '5/50', 'lat1': '40/50', 'lat2': '3/50', 'lat3': '6/50', 'lat4': '4/50', 'lat5': '2/50', 'lat6': '3/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '26200000', 'log10_steps_15s': '8.626', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '37390', 'sec': '8.001', 'nonzeros': '1_116', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '0', 'out_of_time': '12', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '6.91', 'w1_log10_5s': '7.01', 'w1_status': 'open', 'w2_log10_5s': '7.17', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
mention FAMILIES.md: …| [`1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`](1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/README.md) | open | Spaghetti | - | F11 |  |…
mention SPAGHETTI_CROSSINGS.md: …| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | 3328 / 123813 / 118484 | 3328 / 47497 / 46418 | 166 / 125 / 25 | 2^6 | 2^13 |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
