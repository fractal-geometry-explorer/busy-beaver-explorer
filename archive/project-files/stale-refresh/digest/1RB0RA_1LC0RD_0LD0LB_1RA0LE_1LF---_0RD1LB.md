# 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB

summary: A bouncer over a 1010… background growing to the left, with defects (000, 00, 11, 111) collecting at the slow right end; chaotic, open. Accelerated run: no halt in 5.75e13 steps.
family field: bouncer over a 10 background with a defect gas  group: G10
verdict: The question is open. A bouncer over a 1010… background growing to the left, with defects (000, 00, 11, 111) collecting at the slow right end; chaotic, open. Lean proves no halt in the first 107 steps (the first 10,000 by the kernel alone), 8 shift rules of the sweeps; the rest of the description below is observation of the run, marked as such.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: power/sqrt | [kernel] 8 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer over a 10 background with a defect gas | [kernel] 8 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [trusted] No halt in the first 4.93&times;1013 steps (region-memo accelerator) | [trusted] No halt in the first 5.75&middot;1013 steps (accelerated run, blocks of 4 and a back symbol) | [heuristic] Macro structure: bouncer over a 10 background with a defect gas | [open] Does it halt from blank tape?
open claim: Not known. E reading 1 halts; in the 5-cell closed language only with 10010/10011 to the right.
explainer sections: ['structure', 'halting', 'proved', 'later', 'shape']

external: {"tracker": {"class": "Structural counter + chaotic edge"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=False K=4 depth=63 compression=207.9 family=None depths=[0, 1, 2, 243368, 41, 57, 81135, 40587, 62, 40592, 45, 10165, 40540, 14, 1, 10137, 20281, 2, 6, 13, 15190, 23, 5068, 10127, 5060, 7, 19, 6, 5052, 10, 17, 12622, 2545, 4, 10, 9, 11, 2549, 2511, 2499, 22, 1283, 1264, 7, 2494, 1260, 10, 18, 39, 1236, 1278, 642, 1813, 14, 20, 12, 628, 30, 27, 32, 325, 1492, 16, 303]
auto-sweep.tsv: {'log10_steps': '10.077', 'macro_steps': '4325000', 'schedule': '4b2@0,12@2944000,12:a@3528000,12:o@4204000', 'result': 'open', 'prev_deepest_claim_log10': '13.7'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '8.42', 'macro': '674000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '8.45', 'macro_2': '694000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '13783040', 'log10steps': '7.14', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '2313216', 'log10steps': '8.97', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '507', 'N': '7711470', 'left_seg': '2:01', 'right_seg': '1:1', 'real': '0/1', 'flip1': '4/50', 'flip3': '3/50', 'unif': '50/50', 'iid': '50/50', 'markov': '30/50', 'lat1': '50/50', 'lat2': '50/50', 'lat3': '50/50', 'lat4': '50/50', 'lat5': '50/50', 'lat6': '50/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '67800000', 'log10_steps_15s': '12.395', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.095', 'nonzeros': '1_214', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '9.56', 'w1_log10_5s': '8.46', 'w1_status': 'open', 'w2_log10_5s': '8.52', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
regaccel: {"K": 4, "date": "2026-11-21", "digits": 14, "lead": "493670", "orient": "fwd", "result": "running", "seconds": 3600, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 248}
mention FAMILIES.md: …| [`1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB`](1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB/README.md) | open | Structural counter + chaotic edge | T102 (2) | F08 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
