# 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE

summary: Family 3 (3a): 3a is 3b with two extra steps at each F0 (as long as F reads a 0 only after a 1, true in every run); right end grows ×4 per cell within bursts, left visits in bursts at irregular times. Not understood; open. Accelerated run: no halt in 3.09e10 steps.
family field: Bursts of left visits (1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_ family)  group: G12
verdict: The question is open, and the machine is not yet understood. It halts only when E reads a 1, which never happened in 2&middot;1010 steps. Its twin (3a ..._0LD0RE, 3b ..._1RB0RE) does the same thing whenever F reads a 0 with a 1 on its left (Lean), and that is the only way F has read a 0 in every run, so the two machines very probably halt or run forever together.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [kernel] The twins agree on F0 after a 1 | [kernel] Shift rules | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 2&middot;1010 steps | [trusted] No halt in the first 3.09&middot;1010 steps (accelerated run, blocks of 4 and a back symbol) | [trusted] F reads a 0 only after a 1 | [heuristic] Growth shape: exp/fixed | [heuristic] Growth | [open] Does it halt from blank tape? | [trusted] One visit function, shared by four machines | [trusted] Related holdouts
open claim: Not known. No macro description of the run is known yet.
explainer sections: ['family', 'tape', 'open', 'shape', 'related-machines']

external: {"tracker": {"class": "Shift-overflow counter"}, "dm_stack": {"pr": 58, "commit": "84769e6", "date": "3 December 2026", "path": "Accelerations/StackReduction/M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_0LD0RE.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_0LD0RE.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "7089d03", "date": "4 December 2026", "identical": true}}}
levgram: pass=False K=4 depth=30 compression=1.3 family=None depths=[0, 9, 2, 4, 9, 2, 3, 15, 0, 2, 3, 3, 2, 4, 2, 0, 2, 2, 0, 5, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.681', 'macro_steps': '1891000', 'schedule': '8b3@0,12b3@689000', 'result': 'open', 'prev_deepest_claim_log10': '10.3'}
affine-sweep.tsv: {'K': '2b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.57', 'macro': '1182000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.58', 'macro_2': '1206000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '1383424', 'log10steps': '6.22', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '11669504', 'log10steps': '7.38', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '252', 'N': '2000000', 'left_seg': '1:1', 'right_seg': '4:1100', 'real': '0/1', 'flip1': '14/50', 'flip3': '32/50', 'unif': '50/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '49/50', 'lat2': '50/50', 'lat3': '39/50', 'lat4': '22/50', 'lat5': '39/50', 'lat6': '40/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '152200000', 'log10_steps_15s': '9.201', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.321', 'nonzeros': '102', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '1', 'sweep_log10_30s': '7.17', 'w1_log10_5s': '6.67', 'w1_status': 'open', 'w2_log10_5s': '6.74', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "two counters, head bouncing between them", "best": {"L": {"side": "L", "q": "C", "M": "", "E": "0011", "D1": "0111", "q2": "B", "M2": "", "F": "0111", "D0": "0011", "cnt": 546980, "nmax": 12}, "R": {"side": "R", "q": "B", "M": "", "E": "10", "D1": "0100", "q2": "C", "M2": "", "F": "00", "D0
related same_table: 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA
related same_tapes: 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE
mention EQUIVALENCES.md: …- **F02.** `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` and `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` need "F reads 0…
mention FAMILIES.md: …| [`1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE`](1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE/README.md) | open | Shift-overflow counter | T9 (4) | F02 |  |…
mention followup/deepmind-pairstack.md: …| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` | 0-runs, separators 2..4, stride 1 | - | - | 9 | 6.2 |  |…
mention LEADS-50(5 Dec): …| 34 | G12 family 3: 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF, 1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF, 1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF, 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE, 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE | The base machine's binary-counter hierarchy has exactly doubling epochs; run it through the level-tower engine (towerres.levels) and look for an H2-style residue argument at the F0/B1 events. | Five holdouts are one question (Lean reductions exist for 3a; 3a = 3b…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
