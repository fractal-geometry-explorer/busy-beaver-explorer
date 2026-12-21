# 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD

summary: Bouncer whose tape, at the left end of each sweep, is blocks of 1s, almost all of length 3 mod 4, separated by single 0s; it halts only if A reads 0 in front of 1 (1 0)^n 0, and A always sees 1 1 1 or 1 1 0 1 1.
family field: two-sided bouncer, blocks 1^(4k+3) 0 with irregular lengths  group: G08
verdict: The question is open. Lean proves the exact family of tapes on which it halts (A&gt;0 1 (1 0)^n 0) and the main shift rules; the C simulator finds no halt in the first 1011 steps, and in that time A only ever reads its 0s in front of 1 1 1 or 1 1 0 1 1.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] How a halt comes about | [kernel] The halting family | [kernel] Shift rules | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 1011 steps | [trusted] What A sees when it reads 0 | [heuristic] Blocks of 4k+3 ones | [heuristic] Growth shape | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. A proof would have to describe the block lengths well enough to show that A never reads 0 in front of 1 (1 0)^n 0; how the lengths 4k+3 evolve is not understood. Window CTL up to 7 cells and n-gram CPS (widths up to 9, see the README for the larger runs) fail.
explainer sections: ['blocks', 'moves', 'halt', 'shape']

external: {"tracker": {"class": "Chaotic 1dCA-like in bouncer"}, "dm_stack": {"pr": 57, "commit": "477ddee", "date": "2 December 2026", "path": "Accelerations/StackReduction/M_1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_HHH0RD.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_HHH0RD.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "6956fc5", "date": "4 December 2026", "identical": true}}}
levgram: pass=False K=1 depth=63 compression=1.2 family=None depths=[0, 538, 539, 1673, 1, 2, 184, 0, 25, 0, 32, 1, 8, 1, 6, 0, 15, 0, 4, 0, 1, 0, 1, 1, 2, 1, 0, 1, 2, 1, 1, 2, 3, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 1, 1, 1, 4, 0, 1, 1, 5, 1, 0, 3, 5, 1, 3, 1, 1, 0, 0, 2, 1, 1]
auto-sweep.tsv: {'log10_steps': '8.073', 'macro_steps': '6543000', 'schedule': '4b@0,12b@5421000,12b:o@5959000', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '3b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.76', 'macro': '650000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.75', 'macro_2': '628000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '474112', 'log10steps': '5.82', 'candidate_proofs': '46709', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '8031232', 'log10steps': '7.37', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '14/50', 'iid': '3/50', 'markov': '1/50', 'lat1': '13/50', 'lat2': '1/50', 'lat3': '3/50', 'lat4': '1/50', 'lat5': '1/50', 'lat6': '3/50', 'raw_signals': 'robust: single and triple flips never halt; gaps: seg 0 (p=1 sea 1): 97% of 69 defect gaps divisible by 2; gaps: seg 1 (p=1 sea 1): 100% of 21 defect gaps divisible by 2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '114600000', 'log10_steps_15s': '9.240', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '6.554', 'nonzeros': '1_026', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '0', 'out_of_time': '11', 'hung': '1', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '3', 'sweep_back': '1', 'sweep_log10_30s': '6.86', 'w1_log10_5s': '6.80', 'w1_status': 'open', 'w2_log10_5s': '6.85', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "D", "M": "", "E": "0", "D1": "1111", "q2": "A", "M2": "", "F": "1", "D0": "1011", "cnt": 510757, "nmax": 10}}, "family": "F11"}
mention FAMILIES.md: …| [`1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD`](1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD/README.md) | open | Chaotic 1dCA-like in bouncer | - | F11 |  |…
mention followup/deepmind-pairstack.md: …| `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD` | 1-runs, separators 1..3, stride 1 | - | - | 11 | 7.1 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
