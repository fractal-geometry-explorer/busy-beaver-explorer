# 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC

summary: Zigzag rewriting between blocks 1^a 0^b and blocks 1^(3k+2) 0; the left end grows in rare bursts of multiples of 1,065 cells that rebuild the leftmost structure further left. Accelerated run: no halt in 1.27e10 steps.
family field: zigzag rewriter with left-end bursts  group: G09
verdict: The question is open. The head does not sweep the whole tape each time: it zigzags, rewriting the tape between two forms (blocks 1^a 0^b at the left turn, blocks of ones of length 3k+2 separated by single 0s at the right turn). Turns at the left end are rare (9 in the first 3&middot;106 steps); the left end grows in bursts whose sizes are multiples of 1,065 cells, after which the first hundreds of cells of the tape are exactly as before. The sweep rules are proved in Lean; the burst mechanism is not understood. Lean proves no halt in the first 107 steps (10,000 by the kernel alone); the C simulator finds none in 109.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.27&middot;1010 steps (accelerated run, blocks of 3 and a back symbol) | [heuristic] Growth shape: sqrt/sqrt | [kernel] The sweep rules | [heuristic] Bursts of 1,065 cells | [heuristic] A burst rebuilds the left end | [trusted] The halt needs A&gt;1 0 | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The burst sizes suggest an exact recursive structure (multiples of 1,065 = 3&middot;5&middot;71), which has not been found.
explainer sections: ['shape', 'structure', 'sweeps', 'halting', 'related-machines']

external: {"tracker": {"class": "Spaghetti"}}
levgram: pass=False K=1 depth=63 compression=4.8 family=None depths=[0, 2295, 2169, 178, 1263, 574, 406, 78, 228, 191, 141, 50, 68, 29, 34, 29, 38, 1, 13, 48, 36, 3, 0, 3, 11, 3, 12, 3, 0, 2, 0, 2, 0, 0, 12, 11, 1, 1, 12, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 15, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2]
auto-sweep.tsv: {'log10_steps': '7.996', 'macro_steps': '4491000', 'schedule': '8b3@0', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '5b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.74', 'macro': '502000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.74', 'macro_2': '500000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '714752', 'log10steps': '6.05', 'candidate_proofs': '23', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '4422656', 'log10steps': '7.01', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '504', 'N': '7620480', 'left_seg': '1:0', 'right_seg': '1:1', 'real': '0/1', 'flip1': '5/50', 'flip3': '14/50', 'unif': '50/50', 'iid': '50/50', 'markov': '39/50', 'lat1': '49/50', 'lat2': '43/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 3,4,5 never halt (lat1 98%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '3b', 'macro_15s': '147400000', 'log10_steps_15s': '8.854', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '28383', 'sec': '8.001', 'nonzeros': '1_650', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '5', 'out_of_time': '5', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '5', 'sweep_back': '1', 'sweep_log10_30s': '6.91', 'w1_log10_5s': '6.94', 'w1_status': 'open', 'w2_log10_5s': '7.06', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"L": {"side": "L", "q": "C", "M": "", "E": "00", "D1": "111", "q2": "D", "M2": "", "F": "11", "D0": "101", "cnt": 285404, "nmax": 12}}, "family": "F11"}
related same_table: 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA, 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD
mention FAMILIES.md: …| [`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC`](1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/README.md) | open | Spaghetti | T54 (3) | F11 |  |…
mention SPAGHETTI_CROSSINGS.md: …| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` | 2718 / 23206 / 19243 | 2718 / 3169 / 2419 | 1358 / 299 / 41 | 2^6 | 2^14 |…
mention LEADS-50(5 Dec): …| 31 | 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC, 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD, 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC | Every sweep rewrites the tape between two codes for a list of numbers (1^(3k+2) and 1^(3a+1)); write the sweep as an exact map on number lists (each element affine plus carries). | A list map turns three chaotic-looking bouncers into a Collatz-like list system that the existing tools (rsys, basins, collat…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
