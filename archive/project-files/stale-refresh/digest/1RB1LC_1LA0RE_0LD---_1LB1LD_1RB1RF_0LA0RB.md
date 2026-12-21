# 1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB

summary: Sweeps back and forth over a period-11 background (01010111101 and its rightward form 10101010010) with a soup of (01)^k, 1^3, 1^4 pieces; the clean zone at the left end grows; a halt needs B or F to read 0 just right of 1 1. Accelerated run: no halt in 1.94e10 steps.
family field: sweeping transducer: period-11 background with a growing clean zone  group: G09
verdict: The question is open. Sweeps back and forth over a period-11 background (01010111101 and its rightward form 10101010010) with a soup of (01)^k, 1^3, 1^4 pieces; the clean zone at the left end grows; a halt needs B or F to read 0 just right of 1 1. Lean proves the sweep rules over the background words and the only local pattern that leads to a halt; no halt in 109 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.94&middot;1010 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] Growth shape: sqrt/sqrt | [kernel] The sweeps cross the background words whole | [kernel] The only way to a halt | [heuristic] What the tape looks like | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. In 109 steps B read a 0 with a 1 on its left about 4.2·107 times, and every time the cell before that 1 was a 0; nothing known rules out a second 1 there.
explainer sections: ['shape', 'big-picture', 'sweeps', 'halting', 'related-machines']

external: {"tracker": {"class": "Unknown"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB1LC_1LA0RE_0LDHHH_1LB1LD_1RB1RF_0LA0RB.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RB1LC_1LA0RE_0LDHHH_1LB1LD_1RB1RF_0LA0RB.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=False K=1 depth=63 compression=1.3 family=None depths=[0, 0, 525, 0, 385, 525, 2, 1591, 73, 4, 0, 10, 32, 1, 0, 61, 9, 2, 0, 0, 6, 0, 0, 3, 3, 0, 1, 6, 1, 6, 0, 1, 0, 0, 0, 7, 2, 4, 1, 1, 2, 16, 3, 19, 0, 1, 2, 4, 0, 1, 0, 3, 2, 2, 3, 3, 0, 3, 1, 1, 1, 2, 0, 1]
auto-sweep.tsv: {'log10_steps': '7.819', 'macro_steps': '2849000', 'schedule': '8b3@0,12b3@1050000,10b2@1973000,12b2@2714000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '5b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.79', 'macro': '700000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.81', 'macro_2': '732000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '12008448', 'log10steps': '7.08', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '7994368', 'log10steps': '7.32', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '1:0', 'right_seg': '1:1', 'real': '0/1', 'flip1': '7/50', 'flip3': '21/50', 'unif': '50/50', 'iid': '50/50', 'markov': '35/50', 'lat1': '49/50', 'lat2': '26/50', 'lat3': '28/50', 'lat4': '21/50', 'lat5': '14/50', 'lat6': '19/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '77400000', 'log10_steps_15s': '8.933', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '40408', 'sec': '8.001', 'nonzeros': '682', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '9', 'out_of_time': '2', 'hung': '1', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '5', 'sweep_back': '1', 'sweep_log10_30s': '7.05', 'w1_log10_5s': '6.88', 'w1_status': 'open', 'w2_log10_5s': '7.02', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA
mention FAMILIES.md: …| [`1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB`](1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB/README.md) | open | Unknown | T75 (2) | F01 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
