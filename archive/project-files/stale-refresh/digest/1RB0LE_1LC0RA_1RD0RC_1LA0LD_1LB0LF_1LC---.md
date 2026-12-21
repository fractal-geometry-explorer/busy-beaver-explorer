# 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---

summary: Two-sided bouncer: runs of the 6-cell word 001011 and blocks 000 10 11 0 11 0 11 on the left, stretches of 1010&hellip; separated by 00 on the right; the mixture changes irregularly. Open. Accelerated run: no halt in 1.27e10 steps.
family field: two-sided bouncer, words 001011 / (10)<sup>n</sup> 00, chaotic  group: G08
verdict: The question is open. Lean proves two erasing runs and the situations that lead to a halt (kernel), and no halt in the first 107 steps (native_decide); the C simulator finds no halt in 109 steps. What it does. At the left end the tape is a mix of runs of the word 001011 and short blocks like 000 10 11 0 11 0 11; at the right end it is stretches of 1010&hellip; separated by 00. The sweeps translate between the two; C erases blocks of 1s going right and D erases them going left. The mixture changes without visible order. Where a halt would come from. Only F reading a 1 halts; F is entered from E reading a 1, so 1 E&gt;1 halts. F itself is rare (111 thousand visits in 2&middot;108 steps), always on a 0.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.27&middot;1010 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] Growth shape: sqrt/sqrt | [kernel] Shift rules | [kernel] The halting situations | [trusted] F never reads a 1 in 2&middot;108 steps | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. NGramCPS with n &le; 10 and window CTL with K &le; 7 leave it open.
explainer sections: ['words', 'halt', 'shape', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=1 depth=63 compression=2.0 family=None depths=[0, 276, 1375, 0, 2663, 33, 13, 18, 0, 0, 1, 10, 0, 1, 2, 7, 3, 3, 4, 3, 1, 3, 5, 4, 1, 1, 2, 5, 1, 1, 2, 3, 2, 1, 4, 5, 1, 1, 1, 6, 2, 2, 1, 2, 1, 1, 1, 1, 0, 3, 2, 3, 2, 1, 1, 3, 2, 1, 1, 3, 2, 3, 0, 3]
auto-sweep.tsv: {'log10_steps': '8.333', 'macro_steps': '2337000', 'schedule': '6b3@0,10b@1089000,12b@1724000,12b:o@2217000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.55', 'macro': '778000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.55', 'macro_2': '772000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '434176', 'log10steps': '5.66', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '4066304', 'log10steps': '6.92', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '2:10', 'right_seg': '1:1', 'real': '0/1', 'flip1': '0/50', 'flip3': '1/50', 'unif': '42/50', 'iid': '37/50', 'markov': '17/50', 'lat1': '32/50', 'lat2': '41/50', 'lat3': '39/50', 'lat4': '21/50', 'lat5': '22/50', 'lat6': '40/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '32000000', 'log10_steps_15s': '9.187', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '7.209', 'nonzeros': '682', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '11', 'out_of_time': '1', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.84', 'w1_log10_5s': '7.73', 'w1_status': 'open', 'w2_log10_5s': '7.88', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
related same_table: 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---
mention FAMILIES.md: …| [`1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`](1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---/README.md) | open | Unknown | T90 (2) | F11 |  |…
mention followup/warm-history-ngram.md: …| 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---, 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC--- | `CTLv1` |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
