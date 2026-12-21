# 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA

summary: A bouncer over the 5-cell word 11100 grows to the right; the slow left side is a dense irregular mixture of runs of 1 to 6 ones; chaotic, open. Accelerated run: no halt in 6.57e11 steps.
family field: bouncer over a 11100 background, chaotic slow side  group: G10
verdict: The question is open. A bouncer over the 5-cell word 11100 grows to the right; the slow left side is a dense irregular mixture of runs of 1 to 6 ones; chaotic, open. Lean proves no halt in the first 107 steps (the first 10,000 by the kernel alone), 8 shift rules of the sweeps; the rest of the description below is observation of the run, marked as such.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 6.57&middot;1011 steps (accelerated run, blocks of 5 and a back symbol) | [heuristic] Growth shape: power/sqrt | [kernel] 8 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer over a 11100 background, chaotic slow side | [kernel] 8 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer over a 11100 background, chaotic slow side | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. F reading 0 halts. The 5-cell closed language puts 01110 to the left of the head; the right side is unconstrained (it allows blank tape after the head).
explainer sections: ['structure', 'halting', 'proved', 'later', 'shape']

external: {"tracker": {"class": "Spaghetti"}, "dm_stack": {"pr": 56, "commit": "9911f2d", "date": "2 December 2026", "path": "Accelerations/StackReduction/M_1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_HHH0RA.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_HHH0RA.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "76a558a", "date": "3 December 2026", "identical": true}}}
levgram: pass=False K=5 depth=63 compression=2.2 family=None depths=[0, 696, 843, 1618, 752, 525, 295, 180, 149, 118, 111, 93, 71, 60, 55, 41, 48, 41, 53, 34, 36, 29, 23, 13, 18, 21, 16, 23, 22, 22, 11, 12, 14, 11, 11, 11, 13, 18, 7, 10, 10, 8, 6, 5, 8, 6, 4, 6, 7, 9, 4, 6, 4, 7, 10, 5, 6, 6, 6, 5, 7, 5, 7, 6]
auto-sweep.tsv: {'log10_steps': '8.765', 'macro_steps': '2347000', 'schedule': '5b3@0,5b2@1270000,5b2:a@1833000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.14', 'macro': '820000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.18', 'macro_2': '914000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '502784', 'log10steps': '5.73', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '6942720', 'log10steps': '7.16', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '512', 'N': '7864320', 'left_seg': '1:0', 'right_seg': '1:1', 'real': '0/1', 'flip1': '6/50', 'flip3': '14/50', 'unif': '50/50', 'iid': '50/50', 'markov': '11/50', 'lat1': '44/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,3,5 never halt (lat1 88%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '5b', 'macro_15s': '21000000', 'log10_steps_15s': '10.031', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '46764', 'sec': '8.001', 'nonzeros': '713', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '0', 'out_of_time': '12', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.44', 'w1_log10_5s': '7.29', 'w1_status': 'open', 'w2_log10_5s': '7.37', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
mention FAMILIES.md: …| [`1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA`](1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/README.md) | open | Spaghetti | - | F11 |  |…
mention SPAGHETTI_CROSSINGS.md: …| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 10764 / 31687 / 30074 | 10668 / 12158 / 12027 | 36 / 277 / 211 | 2^13 | 2^13 |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
