# 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF

summary: A bouncer over the background 10 with many short walls; the domains between walls are longest at the left end and shrink roughly by halves toward the right, where the tape is a dense mix of short periodic pieces. No rule for the walls is known. Accelerated run: no halt in 2.27e13 steps.
family field: period-2 bouncer with many walls  group: G10
verdict: The question is open. The head sweeps the whole tape. The background is the pair 10, and the leftward sweep over it is a proved shift rule. Short walls (1, 0, 000, 0000 and phase changes) split it into domains whose lengths fall roughly by halves from the left end to the right end. How the walls move has not been made into a rule. Lean proves no halt in the first 10,000 steps by the kernel alone and in the first 107 with native_decide, and proves the shift rules of the sweeps (lean/Rules.lean); the C simulator finds no halt in the first 109 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 2.27&middot;1013 steps (accelerated run, blocks of 4) | [heuristic] Growth shape: power/sqrt | [kernel] Shift rules of the sweeps | [heuristic] Domains shrinking by halves | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The machine halts on C1, reached as B&gt;0 1 (B reads 0, moves right onto a 1). Inside a domain of 10 the sweeps never do that; whether a wall ever does is open, and the walls have no known rule.
explainer sections: ['tape', 'seen', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Structural counter + chaotic edge"}}
levgram: pass=False K=4 depth=63 compression=2.8 family=None depths=[0, 1, 1, 3, 1, 1, 2, 2, 1, 0, 4, 17446, 17445, 1, 17433, 8720, 3, 48, 6483, 2188, 604, 4897, 2344, 1780, 1414, 1220, 2870, 1344, 744, 1247, 1890, 2161, 1630, 1537, 1007, 1257, 1639, 1352, 1109, 1273, 1294, 1321, 856, 924, 948, 910, 867, 924, 799, 787, 817, 738, 753, 676, 655, 668, 655, 616, 646, 616, 543, 524, 518, 518]
auto-sweep.tsv: {'log10_steps': '9.17', 'macro_steps': '4699000', 'schedule': '6b3@0,12b@4123000,8@4564000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.68', 'macro': '716000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.65', 'macro_2': '688000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14076928', 'log10steps': '7.15', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '3432448', 'log10steps': '8.88', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '2:10', 'right_seg': '1:1', 'real': '0/1', 'flip1': '8/50', 'flip3': '20/50', 'unif': '50/50', 'iid': '50/50', 'markov': '6/50', 'lat1': '47/50', 'lat2': '16/50', 'lat3': '28/50', 'lat4': '22/50', 'lat5': '18/50', 'lat6': '36/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4', 'macro_15s': '26400000', 'log10_steps_15s': '11.082', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '5.221', 'nonzeros': '1_036', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '8.39', 'w1_log10_5s': '7.83', 'w1_status': 'open', 'w2_log10_5s': '7.84', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
related same_table: 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC
mention FAMILIES.md: …| [`1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF`](1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/README.md) | open | Structural counter + chaotic edge | T21 (4) | F08 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
