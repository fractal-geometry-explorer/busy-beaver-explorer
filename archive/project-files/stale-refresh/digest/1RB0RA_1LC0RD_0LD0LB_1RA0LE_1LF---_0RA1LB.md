# 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB

summary: A fixed gadget at the left end sends a marker 111 left through a block of 10s, 12 pairs per trip, leaving 15 pairs behind each time; the phase map grows the block by about 5/4 per phase until a remainder case breaks the pattern at step about 4.4e5, after which the tape is a row of a dozen or so units (10)^a 1110 (10)^b that change in an irregular way; open. Accelerated run: no halt in 1.54e13 steps.
family field: marker transfer at a fixed left gadget, then a growing row of chaotic units  group: G05
verdict: The question is open. Lean proves the transfer cycle for every block length and every rest of the tape, k cycles at once, and that the run from blank tape reaches it (step 16,718) and finishes the first phase with it (step 29,508). The phases of the first regime follow a Collatz-like map that ends at step about 435,764; what follows has no description yet. No halt in the first 1011 steps.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] The transfer cycle | [native] From blank tape to the cycle | [trusted] No halt in the first 1011 steps | [trusted] No halt in the first 1.54&middot;1013 steps (accelerated run, blocks of 4) | [heuristic] Regime 1: a Collatz-like phase map | [heuristic] Regime 2: a row of units | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: The only halting transition is E reading 1, reached when D reads a 1, erases it and moves left onto another 1. The proved cycle never does that; whether regime 2 can is open.
explainer sections: ['shape', 'cycle', 'phases', 'units', 'halt', 'proved']

external: {"tracker": {"class": "Unknown"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RA1LB.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RA1LB.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=False K=4 depth=63 compression=66.2 family=None depths=[0, 1, 33773, 33972, 33795, 76, 78, 185, 8547, 28, 16811, 33584, 56, 41, 34, 8437, 2228, 5309, 3113, 3507, 1996, 37, 2271, 2963, 2534, 1872, 1533, 598, 1152, 1146, 868, 561, 457, 495, 154, 240, 138, 145, 103, 114, 64, 42, 49, 20, 19, 24, 14, 13, 10, 3, 4, 4, 0, 2, 3, 1, 2, 0, 2, 0, 2, 1, 1, 2]
auto-sweep.tsv: {'log10_steps': '8.83', 'macro_steps': '1811000', 'schedule': '8b2@0,8b2:a@1019000,12b@1564000', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.67', 'macro': '480000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.70', 'macro_2': '500000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '13454336', 'log10steps': '7.13', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '3390464', 'log10steps': '8.61', 'candidate_proofs': '60', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:0', 'right_seg': '2:10', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '44/50', 'iid': '20/50', 'markov': '20/50', 'lat1': '17/50', 'lat2': '2/50', 'lat3': '6/50', 'lat4': '0/50', 'lat5': '3/50', 'lat6': '2/50', 'raw_signals': 'lattice: defects on lattice mod 4 never halt (lat1 34%); robust: single and triple flips never halt'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '47600000', 'log10_steps_15s': '10.828', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'OVER_LOOPS', 'loops': '49916', 'sec': '2.736', 'nonzeros': '195', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '7.81', 'w1_log10_5s': '7.93', 'w1_status': 'open', 'w2_log10_5s': '7.89', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
mention FAMILIES.md: …| [`1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB`](1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB/README.md) | open | Unknown | T102 (2) | F11 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
