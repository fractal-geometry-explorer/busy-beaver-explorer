# 1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF

summary: Family 3a: T = 1RB1LE_1RC1LD_... with states renamed, started in state B (Lean); same counter hierarchy; open.
family field: One machine and its shadow, 3-cell binary counters (G12 family 3a)  group: G12
verdict: The question is open. Lean proves no halt in the first 107 steps; the C simulator finds none in 1011. Reduced to one machine. Lean proves this is 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF with renamed states, started in state B. See that machine for the mechanism.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1011 steps | [kernel] M3 is T with its states renamed | [kernel] T and M1 make the same run until a 0 sits within two cells left of A reading a 1 | [native] T and M1 agree for the first 107 steps | [trusted] T and M1 agree for the first 1011 steps | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. It halts iff T started in state B halts (proved); the rules of T's higher counter levels are not known, so there is no argument either way.
explainer sections: ['family', 'm3', 'halt', 'counters', 'epochs', 'open', 'related-machines']

external: {"tracker": {"class": "Shift-overflow counter"}}
levgram: pass=False K=1 depth=38 compression=1.0 family=None depths=[0, 2, 9, 2, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 2, 0, 2, 1, 4, 1, 2, 1, 0, 0, 1, 0, 2, 1, 2, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.659', 'macro_steps': '1983000', 'schedule': '8b3@0,10b3@757000,12b3@1419000', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.13', 'macro': '598000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.14', 'macro_2': '622000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '2575360', 'log10steps': '6.59', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '4873216', 'log10steps': '7.02', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '139', 'N': '2000000', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '0/50', 'flip3': '9/50', 'unif': '45/50', 'iid': '35/50', 'markov': '19/50', 'lat1': '32/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,3,5 never halt (lat1 64%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '26000000', 'log10_steps_15s': '8.650', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.79', 'nonzeros': '68', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '7', 'out_of_time': '5', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.19', 'w1_log10_5s': '7.21', 'w1_status': 'open', 'w2_log10_5s': '7.42', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "B", "M": "", "E": "1", "D1": "0110", "q2": "F", "M2": "", "F": "0", "D0": "1011", "cnt": 243109, "nmax": 7}}, "family": "F02"}
related same_table: 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF
mention FAMILIES.md: …| [`1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF`](1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF/README.md) | open | Shift-overflow counter | T121 (2) | F02 |  |…
mention LEADS-50(5 Dec): …| 34 | G12 family 3: 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF, 1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF, 1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF, 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE, 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE | The base machine's binary-counter hierarchy has exactly doubling epochs; run it through the level-tower engine (towerres.levels) and look for an H2-style residue argument at the F0/B1 events. | Five holdouts are one ques…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
