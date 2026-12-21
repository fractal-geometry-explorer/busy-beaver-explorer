# 1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF

summary: A bouncer over a 1010… background (fast left side) with a slowly growing right end where defects (00, 11, longer gaps) accumulate; chaotic, open. Close relative of 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF (part03). Accelerated run: no halt in 1.88e13 steps.
family field: bouncer over a 10 background with a defect gas  group: G10
verdict: The question is open. A bouncer over a 1010… background (fast left side) with a slowly growing right end where defects (00, 11, longer gaps) accumulate; chaotic, open. Close relative of 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF (part03). Lean proves no halt in the first 107 steps (the first 10,000 by the kernel alone), 8 shift rules of the sweeps; the rest of the description below is observation of the run, marked as such.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.88&middot;1013 steps (accelerated run, blocks of 4) | [heuristic] Growth shape: power/sqrt | [kernel] 8 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer over a 10 background with a defect gas | [kernel] 8 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer over a 10 background with a defect gas | [open] Does it halt from blank tape?
open claim: Not known. E reading 1 halts. In the 5-cell closed language this needs 1010x on the left and a 1 under the head; every right window starting with 1 is allowed, so the language does not locate the halt.
explainer sections: ['structure', 'halting', 'proved', 'later', 'shape']

external: {"tracker": {"class": "Structural counter + chaotic edge"}}
levgram: pass=False K=4 depth=63 compression=2.8 family=None depths=[0, 91, 82, 274, 212, 59, 18, 24, 26, 22, 19, 17006, 17019, 20, 16985, 20, 8519, 13, 51, 6318, 2132, 815, 3070, 2365, 1737, 564, 1303, 2995, 1208, 1313, 1090, 2302, 1582, 1438, 1955, 1727, 1149, 994, 1534, 1075, 1305, 1452, 988, 974, 1219, 1012, 727, 752, 844, 840, 757, 769, 731, 633, 635, 675, 689, 693, 604, 614, 583, 544, 576, 569]
auto-sweep.tsv: {'log10_steps': '9.064', 'macro_steps': '4533000', 'schedule': '6b3@0,4@3945000,8@4393000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.61', 'macro': '700000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.62', 'macro_2': '716000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14627840', 'log10steps': '7.17', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '3623936', 'log10steps': '8.91', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '2:10', 'right_seg': '2:01', 'real': '0/1', 'flip1': '8/50', 'flip3': '21/50', 'unif': '50/50', 'iid': '46/50', 'markov': '2/50', 'lat1': '35/50', 'lat2': '27/50', 'lat3': '21/50', 'lat4': '20/50', 'lat5': '12/50', 'lat6': '13/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4', 'macro_15s': '26400000', 'log10_steps_15s': '11.064', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.991', 'nonzeros': '948', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '8.35', 'w1_log10_5s': '7.74', 'w1_status': 'open', 'w2_log10_5s': '7.74', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
mention FAMILIES.md: …| [`1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF`](1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF/README.md) | open | Structural counter + chaotic edge | T12 (4) | F08 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
