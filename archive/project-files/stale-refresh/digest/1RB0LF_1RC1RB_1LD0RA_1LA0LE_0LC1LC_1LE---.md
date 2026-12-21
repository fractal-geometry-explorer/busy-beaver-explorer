# 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---

summary: A bouncer over the background 0111, written (0111)^2 after a sweep to the right and 01001111 after a sweep to the left; the tape is a few long domains of it separated by short defects, which drift and change length from sweep to sweep with no known rule. Accelerated run: no halt in 9.26e14 steps.
family field: period-4/8 bouncer with a few drifting defects  group: G10
verdict: The question is open. The head sweeps the whole tape. Its background is 0111 (after a sweep to the right) or the period-8 word 01001111 (after a sweep to the left), and the sweeps over it in both directions are proved shift rules. A handful of short defects split the background into long domains, and how the defects move and grow has not been made into a rule. Lean proves no halt in the first 10,000 steps by the kernel alone and in the first 107 with native_decide, and proves the shift rules of the sweeps (lean/Rules.lean); the C simulator finds no halt in the first 109 steps.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 9.26&middot;1014 steps (accelerated run, block size re-probed) | [heuristic] Growth shape: power/sqrt | [kernel] Shift rules of the sweeps | [heuristic] A few long domains | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The machine halts on F1, reached as 1 A&gt;1 (A reads 1, moves left onto a 1). The sweeps over the background never produce it; a halt would have to come from a defect, and the defects have no known rule.
explainer sections: ['background', 'defects', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=8 depth=28 compression=4.4 family=None depths=[0, 0, 16, 13, 17, 32, 75, 740, 309, 47, 143, 896, 551, 64, 78, 98, 110, 78, 61, 70, 129, 119, 77, 24, 14, 9, 5, 5, 1]
auto-sweep.tsv: {'log10_steps': '14.965', 'macro_steps': '15455000', 'schedule': '8b@0', 'result': 'open', 'prev_accel_log10': '14.967', 'prev_deepest_claim_log10': '15.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.47', 'macro': '1296000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.50', 'macro_2': '1372000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '528384', 'log10steps': '5.91', 'candidate_proofs': '7567', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '6b', 'sample': 'edge', 'macro': '13617152', 'log10steps': '8.49', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '1:1', 'right_seg': '8:11101001', 'real': '0/1', 'flip1': '3/50', 'flip3': '11/50', 'unif': '47/50', 'iid': '43/50', 'markov': '25/50', 'lat1': '38/50', 'lat2': '22/50', 'lat3': '2/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 4,5,6 never halt (lat1 76%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '152400000', 'log10_steps_15s': '9.537', 'status_15s': 'open', 'K_240s': '6b', 'macro_240s': '3639400000', 'log10_steps_240s': '10.926', 'status_240s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.667', 'nonzeros': '4_948', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '4', 'out_of_time': '8', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '8.04', 'w1_log10_5s': '7.63', 'w1_status': 'open', 'w2_log10_5s': '7.63', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "two counters, head bouncing between them", "best": {"L": {"side": "L", "q": "E", "M": "", "E": "10", "D1": "1111", "q2": "B", "M2": "", "F": "01", "D0": "1101", "cnt": 672839, "nmax": 67}, "R": {"side": "R", "q": "B", "M": "", "E": "00", "D1": "11", "q2": "E", "M2": "", "F": "10", "D0": "01
related same_table: 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---, 1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF
mention FAMILIES.md: …| [`1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---`](1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---/README.md) | open | Unknown | T27 (3) | F11 |  |…
mention followup/write-only-test.md: …| 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE--- | leftward | 9 | 0.248 | 0.0002 (454) | period-4/8 bouncer with a few drifting defects |…
mention followup/reprobe.md: …| `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` | 10^9.1 (6b) | 10^15.0 |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
