# 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD

summary: A bouncer over the background 10 with many short walls; the domain lengths near the left end come close to halving (16674, 4137, 4135, 2065, 1065, 501, ...), suggesting a counter, but no rule for the walls is known. Accelerated run: no halt in 3.09e13 steps.
family field: period-2 bouncer with walls, halving domain lengths  group: G10
verdict: The question is open. The head sweeps the whole tape. The background is the pair 10, and the leftward sweep over it is a proved shift rule. Short walls split it into domains whose lengths near the left end nearly halve one after the other, which suggests a binary counter, but the rule by which the walls move has not been found. Lean proves no halt in the first 10,000 steps by the kernel alone and in the first 107 with native_decide, and proves the shift rules of the sweeps (lean/Rules.lean); the C simulator finds no halt in the first 109 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 3.09&middot;1013 steps (accelerated run, blocks of 4) | [heuristic] Growth shape: power/sqrt | [kernel] Shift rules of the sweeps | [heuristic] Nearly halving domains | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The machine halts on B1, reached as A&gt;0 1 (A reads 0, moves right onto a 1). Inside a domain the sweeps never do that; whether a wall ever does is open.
explainer sections: ['tape', 'seen', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Structural counter + chaotic edge"}}
levgram: pass=False K=4 depth=63 compression=5.3 family=None depths=[0, 0, 1, 352, 692, 350, 3, 2, 0, 3, 2, 2, 36081, 1, 0, 18036, 4, 18035, 18037, 3, 5, 3, 4, 7, 13, 12, 8994, 4498, 8, 1127, 4500, 2819, 1412, 570, 1130, 986, 994, 708, 705, 144, 708, 849, 565, 1127, 565, 288, 372, 556, 546, 452, 264, 620, 542, 494, 430, 385, 427, 382, 375, 333, 356, 351, 331, 313]
auto-sweep.tsv: {'log10_steps': '9.165', 'macro_steps': '3472000', 'schedule': '6@0,4@2722000,4:o@3341000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.78', 'macro': '676000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.84', 'macro_2': '734000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14780416', 'log10steps': '7.17', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '2853888', 'log10steps': '8.88', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '507', 'N': '7711470', 'left_seg': '2:10', 'right_seg': '2:10', 'real': '0/1', 'flip1': '0/50', 'flip3': '1/50', 'unif': '37/50', 'iid': '10/50', 'markov': '1/50', 'lat1': '10/50', 'lat2': '9/50', 'lat3': '3/50', 'lat4': '1/50', 'lat5': '0/50', 'lat6': '2/50', 'raw_signals': 'lattice: defects on lattice mod 5 never halt (lat1 20%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4', 'macro_15s': '41800000', 'log10_steps_15s': '11.495', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '7.304', 'nonzeros': '1_073', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '0', 'sweep_log10_30s': '8.44', 'w1_log10_5s': '7.98', 'w1_status': 'open', 'w2_log10_5s': '7.88', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
related same_table: 1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE
mention FAMILIES.md: …| [`1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`](1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/README.md) | open | Structural counter + chaotic edge | T21 (4) | F08 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
