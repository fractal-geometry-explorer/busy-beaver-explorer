# 1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE

summary: A tape of hundreds of blocks of pairs 10 separated by short separators (0, 000, 110, 11 110). A few large blocks at the left roughly halve in size from one to the next (26719, 6670, 6669, 3334, 1683, 823, ...); hundreds of small ones fill the right. The width grows like the square root of the step count. Counter-like, not understood; halting open. Accelerated run: no halt in 1.73e13 steps.
family field: many-block counter (halving sizes)  group: G10
verdict: The question is open. With a = 10 and b = 110, the tape at the extensions is a list of blocks a^x separated by 0, 0^3, b or 1^2 b. At step 9,866,788,243 there are 453 blocks; the largest are 26719, 6670, 6669, 3334, 1683, 823 (each about half the one before), and 377 of them are shorter than 20. The width grows like 1.14&middot;&radic;t. The sweeps are proved in Lean; the block rule is not known.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.73&middot;1013 steps (accelerated run, blocks of 4) | [heuristic] Growth shape: power/sqrt | [kernel] Sweep rules | [heuristic] Halving block sizes | [heuristic] Square-root width | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The decider pipeline of bbchallenge left it open; no proof either way is recorded here yet.
explainer sections: ['blocks', 'growth', 'shape', 'related-machines']

external: {"tracker": {"class": "Structural counter + chaotic edge"}}
levgram: pass=False K=4 depth=63 compression=5.3 family=None depths=[0, 0, 1, 348, 691, 348, 1, 2, 0, 3, 2, 2, 36081, 1, 0, 18036, 4, 18035, 18037, 3, 5, 3, 4, 7, 13, 12, 8994, 4498, 8, 1127, 4500, 2819, 1412, 570, 1130, 986, 994, 708, 705, 144, 708, 849, 565, 1127, 565, 288, 372, 556, 546, 452, 264, 620, 542, 494, 430, 385, 427, 382, 375, 333, 356, 351, 331, 313]
auto-sweep.tsv: {'log10_steps': '9.192', 'macro_steps': '3439000', 'schedule': '6b2@0,12b@2619000,8@3102000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '4', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.99', 'macro': '594000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.99', 'macro_2': '594000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '13958144', 'log10steps': '7.15', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '2666496', 'log10steps': '8.82', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '2:10', 'right_seg': '1:1', 'real': '0/1', 'flip1': '8/50', 'flip3': '19/50', 'unif': '50/50', 'iid': '50/50', 'markov': '12/50', 'lat1': '45/50', 'lat2': '6/50', 'lat3': '19/50', 'lat4': '5/50', 'lat5': '9/50', 'lat6': '19/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4', 'macro_15s': '31600000', 'log10_steps_15s': '11.250', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '7.48', 'nonzeros': '1_095', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '0', 'sweep_log10_30s': '8.23', 'w1_log10_5s': '8.07', 'w1_status': 'open', 'w2_log10_5s': '7.94', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
related same_table: 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD
mention FAMILIES.md: …| [`1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE`](1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/README.md) | open | Structural counter + chaotic edge | T21 (4) | F08 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
