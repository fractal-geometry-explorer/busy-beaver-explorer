# 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC

summary: Every sweep rewrites the whole tape between two codes for a list of numbers: at the right end it is runs 1^(3k+2) separated by single 0s, at the left end runs 1^(3a+1) separated by 0^(3b+2); the numbers look irregular. Accelerated run: no halt in 1.71e10 steps.
family field: list of numbers rewritten between two run-length codes  group: G10
verdict: The question is open. The tape is a list of numbers that each sweep translates between two codes: runs 1^(3k+2) separated by single 0s when the head is at the right end, runs 1^(3a+1) separated by 0^(3b+2) when it is at the left end. The numbers themselves look irregular. Measured, not proved. Halting needs F on a 0, entered only from A on a 1; F has always found a 1.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.71&middot;1010 steps (accelerated run, blocks of 3 and a back symbol) | [heuristic] Growth shape: power/sqrt | [kernel] Shift rules of the sweeps | [heuristic] Two codes for one list | [heuristic] Never one step from a halt | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The two codes are measured; the map a sweep makes on the list of numbers is not written down, and the numbers look pseudo-random, so this may be a chaotic machine.
explainer sections: ['codes', 'halt', 'shape', 'related-machines']

external: {"tracker": {"class": "Spaghetti"}}
levgram: pass=False K=1 depth=63 compression=2.7 family=None depths=[0, 1497, 1278, 179, 795, 322, 199, 101, 142, 92, 58, 25, 17, 23, 19, 33, 23, 26, 7, 24, 6, 19, 9, 18, 3, 20, 6, 22, 5, 23, 4, 12, 3, 11, 2, 8, 3, 9, 2, 10, 5, 20, 0, 13, 0, 8, 0, 11, 2, 11, 0, 13, 2, 8, 1, 8, 0, 13, 2, 7, 2, 17, 1, 6]
auto-sweep.tsv: {'log10_steps': '7.949', 'macro_steps': '2690000', 'schedule': '8b2@0,12b@772000,12b:s@2001000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.87', 'macro': '472000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.86', 'macro_2': '462000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '501760', 'log10steps': '5.87', 'candidate_proofs': '28', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '2382848', 'log10steps': '6.73', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '503', 'N': '7590270', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '1/50', 'flip3': '1/50', 'unif': '50/50', 'iid': '35/50', 'markov': '15/50', 'lat1': '42/50', 'lat2': '31/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 3,4,5 never halt (lat1 84%); gaps: seg 0 (p=1 sea 1): 100% of 64 defect gaps divisible by 3'}
rleaccel-cpp-sweep.tsv: {'K_15s': '3b', 'macro_15s': '114600000', 'log10_steps_15s': '8.902', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '29134', 'sec': '8.001', 'nonzeros': '1_473', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '7', 'out_of_time': '5', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.11', 'w1_log10_5s': '7.02', 'w1_status': 'open', 'w2_log10_5s': '7.05', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"L": {"side": "L", "q": "C", "M": "", "E": "00", "D1": "111", "q2": "D", "M2": "", "F": "11", "D0": "101", "cnt": 77190, "nmax": 10}}, "family": "F11"}
related same_table: 1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA
mention FAMILIES.md: …| [`1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC`](1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/README.md) | open | Spaghetti | T115 (2) | F11 |  |…
mention SPAGHETTI_CROSSINGS.md: …| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` | 5970 / 41353 / 36803 | 5970 / 10931 / 9646 | 262 / 129 / 40 | 2^5 | 2^6 |…
mention LEADS-50(5 Dec): …| 31 | 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC, 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD, 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC | Every sweep rewrites the tape between two codes for a list of numbers (1^(3k+2) and 1^(3a+1)); write the sweep as an exact map on number lists (each element affine plus carries). | A list map turns three chaotic-looking …
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
