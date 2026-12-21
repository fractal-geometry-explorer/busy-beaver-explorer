# 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC

summary: Runs of 10 pairs separated by markers, and a unary block 1^m at the right end that doubles in chains (m to 2m+12 or 2m+14) while the last pair run pays for it; the chain step is proved in Lean for all parameters, what happens at a chain's end is not yet worked out.
family field: Collatz-like counters (doubling chains of a unary block over a stack of pair runs)  group: G13
verdict: The question is open. One step of a doubling chain is proved in Lean for every size and every tape further left, and the chain rule matches all 776 chain steps of the first 109 steps. What a chain does when its pairs run out depends on the stack of pair runs further left and is not yet a map.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 4.56·1025 steps (accelerated run) | [heuristic] Growth shape: power/power | [kernel] One doubling step, for all parameters | [trusted] The run follows the chain rule | [heuristic] Chain ends work on a stack of pair runs | [kernel] A chain end at a 0 marker | [trusted] How far back the chain ends read | [open] Does it halt from blank tape?
open claim: Not known. The chain step is proved; the missing piece is a map for the chain ends (a stack machine on the pair runs), and then the halting question for that map, which is probably Collatz-like.
explainer sections: ['chain', 'stack', 'shape']

external: {"tracker": {"class": "Cubic Mess"}}
levgram: pass=False K=2 depth=9 compression=12.5 family=None depths=[0, 2119, 3521, 1927, 588, 229, 33, 47, 0, 2]
auto-sweep.tsv: {'log10_steps': '13.752', 'macro_steps': '2209000', 'schedule': '6b2@0,2b2@2188000', 'result': 'open', 'prev_deepest_claim_log10': '25.7'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '10.32', 'macro': '172000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '10.32', 'macro_2': '172000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '12658688', 'log10steps': '7.1', 'candidate_proofs': '85', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '216064', 'log10steps': '11.19', 'candidate_proofs': '1050', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '507', 'N': '7711470', 'left_seg': '2:01', 'right_seg': '2:10', 'real': '0/1', 'flip1': '0/50', 'flip3': '2/50', 'unif': '41/50', 'iid': '49/50', 'markov': '0/50', 'lat1': '49/50', 'lat2': '8/50', 'lat3': '44/50', 'lat4': '4/50', 'lat5': '11/50', 'lat6': '5/50', 'raw_signals': 'order: markov never halts but iid does (98%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '100200000', 'log10_steps_15s': '19.410', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.477', 'nonzeros': '10_836', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '5', 'out_of_time': '5', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '11.89', 'w1_log10_5s': '10.76', 'w1_status': 'open', 'w2_log10_5s': '10.76', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"L": {"side": "L", "q": "C", "M": "01", "E": "00", "D1": "11", "q2": "B", "M2": "00", "F": "10", "D0": "10", "cnt": 39411, "nmax": 200}}, "family": "F10"}
mention FAMILIES.md: …| [`1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC`](1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/README.md) | open | Cubic Mess | - | F10 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
