# 1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF

summary: Family 3a: the shadow of T = 1RB1LE_1RC1LD_...: same run as long as no 0 sits within two cells left of A reading 1 (Lean), checked to 10^11; open.
family field: One machine and its shadow, 3-cell binary counters (G12 family 3a)  group: G12
verdict: The question is open. Lean proves no halt in the first 107 steps; the C simulator finds none in 1011. Reduced to one machine. Lean proves this machine makes the same run as 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF until one of them halts; the C simulator shows they do not part in 1011 steps. See that machine for the mechanism.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1011 steps | [kernel] M3 is T with its states renamed | [kernel] T and M1 make the same run until a 0 sits within two cells left of A reading a 1 | [native] T and M1 agree for the first 107 steps | [trusted] T and M1 agree for the first 1011 steps | [heuristic] The tape (as T's) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. It halts only where the shared part S stops on G0 (proved); whether T's run ever produces that pattern depends on the higher counter levels of T, whose rules are not known.
explainer sections: ['family', 'm1', 'halt', 'counters', 'epochs', 'open', 'related-machines']

external: {"tracker": {"class": "Shift-overflow counter"}}
levgram: pass=False K=1 depth=41 compression=1.1 family=None depths=[0, 3, 9, 3, 1, 5, 1, 0, 4, 1, 1, 1, 0, 1, 1, 0, 0, 2, 1, 2, 0, 5, 3, 0, 0, 1, 0, 0, 2, 0, 1, 1, 0, 2, 0, 2, 2, 1, 0, 0, 1, 1]
auto-sweep.tsv: {'log10_steps': '8.996', 'macro_steps': '2380000', 'schedule': '8b3@0,12b3@909000,12b3:a@1530000', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.05', 'macro': '522000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.08', 'macro_2': '558000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '2794496', 'log10steps': '6.62', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '7740416', 'log10steps': '7.24', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '151', 'N': '2000000', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '2/50', 'flip3': '3/50', 'unif': '41/50', 'iid': '39/50', 'markov': '28/50', 'lat1': '31/50', 'lat2': '0/50', 'lat3': '2/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,5 never halt (lat1 62%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '26000000', 'log10_steps_15s': '8.721', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.536', 'nonzeros': '66', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '7', 'out_of_time': '5', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.15', 'w1_log10_5s': '7.20', 'w1_status': 'open', 'w2_log10_5s': '7.45', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "D", "M": "", "E": "0", "D1": "0011", "q2": "A", "M2": "", "F": "0", "D0": "1110", "cnt": 1153924, "nmax": 10}}, "family": "F02"}
related same_table: 1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB
related same_run: 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF
mention FAMILIES.md: …| [`1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF`](1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF/README.md) | open | Shift-overflow counter | T88 (2) | F02 |  |…
mention LEADS-50(5 Dec): …| 34 | G12 family 3: 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF, 1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF, 1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF, 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE, 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE | The base machine's binary-counter hierarchy has exactly doubling epochs; run it through the level-tower engine (towerres.levels) and look for an H2-style residue argument at the…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
