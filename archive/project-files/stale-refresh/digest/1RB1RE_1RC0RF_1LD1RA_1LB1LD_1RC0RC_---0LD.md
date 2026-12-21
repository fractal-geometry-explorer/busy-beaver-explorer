# 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD

summary: Like its neighbour 1RB0RF_1LC1RD in this batch, every sweep rewrites the whole tape between two codes for a list of numbers: at the right end it is runs 1^(3k+2) separated by single 0s, at the left end runs 1^(3a+1) separated by 0^(3b+2); the numbers look irregular. Accelerated run: no halt in 1.14e10 steps.
family field: list of numbers rewritten between two run-length codes  group: G10
verdict: The question is open. The tape is a list of numbers that each sweep translates between two codes: runs 1^(3k+2) separated by single 0s when the head is at the right end, runs 1^(3a+1) separated by 0^(3b+2) when it is at the left end. The numbers themselves look irregular. Measured, not proved. Halting needs F on a 0, entered only from B on a 1; F has always found a 1.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.14&middot;1010 steps (accelerated run, blocks of 3 and a back symbol) | [heuristic] Growth shape: linear/power | [kernel] Shift rules of the sweeps | [heuristic] Two codes for one list | [heuristic] Never one step from a halt | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The two codes are measured; the map a sweep makes on the list of numbers is not written down, and the numbers look pseudo-random, so this may be a chaotic machine.
explainer sections: ['codes', 'halt', 'shape', 'related-machines']

external: {"tracker": {"class": "Spaghetti"}}
levgram: pass=False K=1 depth=63 compression=20.3 family=None depths=[0, 4174, 3940, 333, 2304, 1026, 712, 142, 405, 344, 251, 92, 127, 49, 69, 51, 67, 4, 27, 88, 64, 6, 4, 4, 21, 4, 22, 3, 2, 2, 0, 5, 2, 4, 20, 21, 0, 2, 21, 2, 0, 1, 2, 1, 1, 1, 0, 2, 1, 3, 0, 1, 1, 23, 1, 1, 0, 1, 0, 2, 1, 2, 0, 1]
auto-sweep.tsv: {'log10_steps': '7.843', 'macro_steps': '1929000', 'schedule': '8b3@0,10b2@783000,12b@1348000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.88', 'macro': '564000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.84', 'macro_2': '516000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '615424', 'log10steps': '5.99', 'candidate_proofs': '22', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '3690496', 'log10steps': '6.94', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:0', 'right_seg': '1:1', 'real': '0/1', 'flip1': '1/50', 'flip3': '7/50', 'unif': '50/50', 'iid': '50/50', 'markov': '40/50', 'lat1': '50/50', 'lat2': '48/50', 'lat3': '7/50', 'lat4': '5/50', 'lat5': '4/50', 'lat6': '3/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '3b', 'macro_15s': '135600000', 'log10_steps_15s': '8.855', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '28591', 'sec': '8.001', 'nonzeros': '1_464', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '5', 'out_of_time': '5', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '6.96', 'w1_log10_5s': '6.99', 'w1_status': 'open', 'w2_log10_5s': '7.10', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"L": {"side": "L", "q": "D", "M": "", "E": "00", "D1": "111", "q2": "A", "M2": "", "F": "11", "D0": "101", "cnt": 291212, "nmax": 12}}, "family": "F11"}
related same_table: 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA, 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC
mention FAMILIES.md: …| [`1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD`](1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/README.md) | open | Spaghetti | T54 (3) | F11 |  |…
mention SPAGHETTI_CROSSINGS.md: …| `1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD` | 586 / 3317 / 2625 | 586 / 999 / 840 | 16 / 6 / 1 | 2^5 | 2^13 |…
mention LEADS-50(5 Dec): …| 31 | 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC, 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD, 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC | Every sweep rewrites the tape between two codes for a list of numbers (1^(3k+2) and 1^(3a+1)); write the sweep as an exact map on number lists (each element affine plus carries). | A list map turns three chaotic-looking bouncers into a Collatz-like list system th…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
