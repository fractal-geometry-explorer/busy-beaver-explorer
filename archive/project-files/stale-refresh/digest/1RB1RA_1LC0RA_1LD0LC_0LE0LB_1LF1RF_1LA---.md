# 1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---

summary: A bouncer over a 1010… background growing to the right, with a slowly growing left end whose outermost 40 runs stay frozen while defects (00, 11, 0000) churn behind them; chaotic, open. Accelerated run: no halt in 3.72e13 steps.
family field: bouncer over a 10 background with a defect gas  group: G10
verdict: The question is open. A bouncer over a 1010… background growing to the right, with a slowly growing left end whose outermost 40 runs stay frozen while defects (00, 11, 0000) churn behind them; chaotic, open. Lean proves no halt in the first 107 steps (the first 10,000 by the kernel alone), 8 shift rules of the sweeps; the rest of the description below is observation of the run, marked as such.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 3.72&middot;1013 steps (accelerated run, blocks of 4) | [heuristic] Growth shape: power/sqrt | [kernel] 8 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer over a 10 background with a defect gas | [kernel] 8 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer over a 10 background with a defect gas | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. F reading 1 halts; in the 5-cell closed language only with 11010/11011 to the right.
explainer sections: ['structure', 'halting', 'proved', 'later', 'shape', 'related-machines']

external: {"tracker": {"class": "Structural counter + chaotic edge"}}
levgram: pass=False K=4 depth=63 compression=2.7 family=None depths=[0, 0, 1, 9, 6, 6, 7, 5, 3, 16306, 16305, 4, 5, 5, 1, 8, 16304, 8155, 4097, 3722, 267, 2713, 710, 2082, 1814, 323, 2447, 1570, 1757, 1430, 1079, 943, 2315, 1261, 953, 1293, 1673, 1033, 1117, 1542, 1194, 1011, 948, 1054, 1004, 808, 850, 945, 823, 718, 829, 728, 797, 647, 692, 704, 589, 657, 579, 551, 581, 549, 552, 549]
auto-sweep.tsv: {'log10_steps': '9.138', 'macro_steps': '4637000', 'schedule': '6b3@0,8b@3889000,12@4347000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.62', 'macro': '652000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.60', 'macro_2': '640000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '13455360', 'log10steps': '7.13', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '3112960', 'log10steps': '8.76', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '2:01', 'real': '0/1', 'flip1': '4/50', 'flip3': '16/50', 'unif': '50/50', 'iid': '50/50', 'markov': '19/50', 'lat1': '47/50', 'lat2': '13/50', 'lat3': '12/50', 'lat4': '22/50', 'lat5': '15/50', 'lat6': '35/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4', 'macro_15s': '31600000', 'log10_steps_15s': '11.182', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '4.848', 'nonzeros': '834', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '8.57', 'w1_log10_5s': '7.82', 'w1_status': 'open', 'w2_log10_5s': '7.84', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
related same_table: 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF
mention FAMILIES.md: …| [`1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---`](1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---/README.md) | open | Structural counter + chaotic edge | T12 (4) | F08 |  |…
mention followup/lap-carry-transducers.md: …| 1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---, 1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---, 1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD--- | carries grow from both ends: no |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
