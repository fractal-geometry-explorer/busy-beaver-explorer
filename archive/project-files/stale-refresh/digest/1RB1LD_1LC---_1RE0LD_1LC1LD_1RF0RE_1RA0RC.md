# 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC

summary: Bouncer growing to the left: blocks of the word 10 separated by short separators (110, 0, 11 110, ...) that act as counter digits; the first block grows steadily, block lengths fall off to the right. Accelerated run: no halt in 2.85e13 steps.
family field: bouncer with a multi-digit counter of 10 blocks (chaotic)  group: G10
verdict: Open. The same kind of structure as 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA: long blocks of a repeated word separated by digit-like separators that change near the left end every sweep and carry to the right.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 2.85&middot;1013 steps (accelerated run, blocks of 4) | [heuristic] Growth shape: power/sqrt | [heuristic] The structure of the run | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. No closed rule set has been found; see the README for what a proof would need.
explainer sections: ['structure', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Structural counter + chaotic edge"}}
levgram: pass=False K=4 depth=63 compression=2.6 family=None depths=[0, 2, 0, 5, 2, 0, 1, 2, 3, 16004, 16006, 0, 3, 6, 3, 6, 15999, 8007, 6, 5482, 1986, 1749, 2334, 153, 2158, 1573, 748, 1127, 1789, 987, 1549, 1282, 1728, 1166, 1181, 849, 1405, 1330, 1008, 1369, 1227, 1237, 1249, 1102, 1096, 812, 1083, 908, 914, 829, 745, 828, 845, 745, 647, 672, 774, 587, 565, 595, 602, 590, 620, 537]
auto-sweep.tsv: {'log10_steps': '9.234', 'macro_steps': '4914000', 'schedule': '6b2@0,4@4123000,4:s@4651000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.64', 'macro': '686000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.59', 'macro_2': '644000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14579712', 'log10steps': '7.17', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '3243008', 'log10steps': '8.82', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '10/50', 'flip3': '26/50', 'unif': '50/50', 'iid': '50/50', 'markov': '2/50', 'lat1': '45/50', 'lat2': '16/50', 'lat3': '28/50', 'lat4': '16/50', 'lat5': '17/50', 'lat6': '36/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4', 'macro_15s': '31400000', 'log10_steps_15s': '11.164', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '5.638', 'nonzeros': '943', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '8.43', 'w1_log10_5s': '7.82', 'w1_status': 'open', 'w2_log10_5s': '7.86', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
related same_table: 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF
mention FAMILIES.md: …| [`1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`](1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/README.md) | open | Structural counter + chaotic edge | T21 (4) | F08 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
