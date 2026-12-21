# 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---

summary: A list of a few large blocks of 1110 separated by short defects (runs of 1s, 0s), which the sweeps rewrite into blocks of 10011110 and back. Block sizes change irregularly (3608, 11238, 1167, 526, 783 at step 4.8*10^9) and the width grows like the square root of the step count. Counter-like, not understood; halting open. Accelerated run: no halt in 1.18e14 steps.
family field: few-block counter with defects  group: G10
verdict: The question is open. With u = 1110, at the right extensions the tape is a few large blocks u^x separated by short defects (1^k, 1^2 0, u^2). The leftward sweeps turn each block into a block of w = 10011110 (the sweeps over 8-cell words are proved in Lean) and the rightward sweeps turn it back. The large blocks grow and split irregularly (104, 108, 96, 41 at step 1.8&middot;106; 3608, 11238, 1167, 526, 783 at step 4.8&middot;109); the width grows like &radic;t. The block rule is not known.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.18&middot;1014 steps (accelerated run, best mode) | [heuristic] Growth shape: power/sqrt | [kernel] Sweep rules | [heuristic] Few large blocks | [heuristic] Square-root width | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The decider pipeline of bbchallenge left it open; no proof either way is recorded here yet.
explainer sections: ['blocks', 'change', 'shape', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=8 depth=28 compression=4.9 family=None depths=[0, 0, 10, 11, 10, 25, 30, 726, 239, 108, 171, 921, 339, 326, 179, 92, 158, 88, 66, 67, 50, 60, 41, 16, 16, 12, 1, 4, 1]
auto-sweep.tsv: {'log10_steps': '14.075', 'macro_steps': '17189000', 'schedule': '8b@0,8b:a@12265000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '5b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.41', 'macro': '1352000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.34', 'macro_2': '1156000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '494592', 'log10steps': '5.71', 'candidate_proofs': '16237', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '8b', 'sample': 'edge', 'macro': '4338688', 'log10steps': '12.84', 'candidate_proofs': '2406', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '1:1', 'right_seg': '8:11010011', 'real': '0/1', 'flip1': '5/50', 'flip3': '26/50', 'unif': '50/50', 'iid': '49/50', 'markov': '44/50', 'lat1': '47/50', 'lat2': '31/50', 'lat3': '7/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 4,5,6 never halt (lat1 94%); gaps: seg 0 (p=1 sea 1): 98% of 40 defect gaps divisible by 2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '172800000', 'log10_steps_15s': '9.591', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.007', 'nonzeros': '875', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '4', 'out_of_time': '8', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '5', 'sweep_back': '1', 'sweep_log10_30s': '7.97', 'w1_log10_5s': '7.55', 'w1_status': 'open', 'w2_log10_5s': '7.55', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "two counters, head bouncing between them", "best": {"L": {"side": "L", "q": "D", "M": "", "E": "10", "D1": "1111", "q2": "A", "M2": "", "F": "01", "D0": "1101", "cnt": 669017, "nmax": 112}, "R": {"side": "R", "q": "A", "M": "", "E": "00", "D1": "11", "q2": "D", "M2": "", "F": "10", "D0": "0
related same_table: 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---, 1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF
mention FAMILIES.md: …| [`1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---`](1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/README.md) | open | Unknown | T27 (3) | F11 |  |…
mention followup/write-only-test.md: …| 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD--- | leftward | 10 | 0.249 | 0.0003 (430) | few-block counter with defects |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
