# 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA

summary: Both ends grow; the tape is long stretches of a 9-cell block (011111011 near the left, 111111100 near the right) interrupted by many short defects whose arrangement changes irregularly from sweep to sweep. Accelerated run: no halt in 1.43e10 steps.
family field: bouncer over 9-cell blocks with irregular defects (chaotic)  group: G10
verdict: Open. The tape is made of a periodic 9-cell pattern with many defects; the first stretch of the pattern grows steadily, the defects behind it look random. No macro structure has been found.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.43&middot;1010 steps (accelerated run, blocks of 3 and a back symbol) | [heuristic] Growth shape: power/sqrt | [heuristic] The structure of the run | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. No closed rule set has been found; see the README for what a proof would need.
explainer sections: ['structure', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Spaghetti"}}
levgram: pass=False K=2 depth=62 compression=4.3 family=None depths=[0, 2452, 1258, 1070, 130, 415, 855, 628, 381, 186, 40, 163, 247, 110, 70, 40, 62, 51, 15, 30, 41, 32, 8, 46, 1, 9, 34, 22, 0, 15, 13, 7, 1, 3, 8, 14, 9, 1, 1, 3, 2, 2, 0, 2, 7, 1, 1, 8, 1, 0, 15, 6, 1, 1, 7, 2, 0, 1, 0, 2, 1, 0, 1]
auto-sweep.tsv: {'log10_steps': '7.951', 'macro_steps': '2547000', 'schedule': '8b3@0,12b2@826000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '3b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.73', 'macro': '790000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.65', 'macro_2': '668000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '1768448', 'log10steps': '6.45', 'candidate_proofs': '19', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '4164608', 'log10steps': '6.99', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '519', 'N': '8080830', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '6/50', 'flip3': '13/50', 'unif': '50/50', 'iid': '50/50', 'markov': '34/50', 'lat1': '49/50', 'lat2': '50/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 3,4,5 never halt (lat1 98%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '3b', 'macro_15s': '131000000', 'log10_steps_15s': '8.927', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '21124', 'sec': '8.003', 'nonzeros': '1_356', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '5', 'out_of_time': '5', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '3', 'sweep_back': '1', 'sweep_log10_30s': '7.40', 'w1_log10_5s': '6.88', 'w1_status': 'open', 'w2_log10_5s': '6.91', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "A", "M": "", "E": "00", "D1": "111", "q2": "D", "M2": "", "F": "11", "D0": "101", "cnt": 286719, "nmax": 12}}, "family": "F11"}
related same_table: 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC, 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD
mention FAMILIES.md: …| [`1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA`](1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA/README.md) | open | Spaghetti | T54 (3) | F11 |  |…
mention SPAGHETTI_CROSSINGS.md: …| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` | 9000 / 46588 / 42470 | 7084 / 9490 / 8534 | 456 / 492 / 331 | 2^13 | 2^14 |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
