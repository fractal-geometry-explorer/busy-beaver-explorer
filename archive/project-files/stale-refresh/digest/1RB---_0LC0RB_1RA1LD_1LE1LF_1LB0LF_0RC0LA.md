# 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA

summary: Moves numbers between binary counters (digits 1000/1100 counting down, 1100/1110 counting up) one unit per engine visit, in nested loops one level deeper each epoch (family X, twin).
family field: G11-X nested counter transfers (1RB---_0LC0RB)  group: G11
verdict: The question is open. The machine moves numbers between binary counters, in nested loops that get deeper each epoch; it halts only if state A lands on a 1. No halt in the first 1011 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] The sweeps of the run | [kernel] The transfer engine, every visit, every size | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1011 steps | [trusted] The same tapes as its twin | [trusted] The engine covers the whole transfer phase | [trusted] The right counter shrinks at each overflow | [heuristic] Growth shape: exp/exp | [heuristic] Transfers between counters, nested | [heuristic] The next epoch runs the same engine one level deeper | [open] Does it halt from blank tape? | [trusted] One visit function, shared by four machines | [trusted] Related holdouts
open claim: Not known. It halts only if A reads a 1; the run is a growing nest of counter transfers whose epoch-to-epoch rule is not decoded.
explainer sections: ['words', 'transfer', 'epochs', 'engine3', 'halt', 'open', 'shape', 'related-machines']

external: {"tracker": {"class": "Shift-overflow counter"}, "dm_stack": {"pr": 57, "commit": "477ddee", "date": "2 December 2026", "path": "Accelerations/StackReduction/M_1RBHHH_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RBHHH_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "6956fc5", "date": "4 December 2026", "identical": true}}}
levgram: pass=False K=1 depth=61 compression=1.1 family=None depths=[1, 4, 31, 0, 2, 1, 7, 1, 3, 1, 6, 0, 3, 0, 6, 0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 1, 3, 0, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0, 4, 0, 2, 0, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 3, 1]
auto-sweep.tsv: {'log10_steps': '8.272', 'macro_steps': '1970000', 'schedule': '8b3@0,12b3@707000,12b3:o@1367000', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.86', 'macro': '518000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.82', 'macro_2': '476000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '1568768', 'log10steps': '6.27', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '11071488', 'log10steps': '7.35', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '289', 'N': '2505630', 'left_seg': '1:0', 'right_seg': '1:1', 'real': '0/1', 'flip1': '15/50', 'flip3': '20/50', 'unif': '50/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '50/50', 'lat2': '49/50', 'lat3': '48/50', 'lat4': '37/50', 'lat5': '45/50', 'lat6': '46/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '121800000', 'log10_steps_15s': '9.083', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.912', 'nonzeros': '107', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '6.98', 'w1_log10_5s': '6.97', 'w1_status': 'open', 'w2_log10_5s': '7.07', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "two counters, head bouncing between them", "best": {"L": {"side": "L", "q": "E", "M": "", "E": "10", "D1": "0100", "q2": "B", "M2": "", "F": "00", "D0": "0110", "cnt": 166163, "nmax": 14}, "R": {"side": "R", "q": "B", "M": "", "E": "0011", "D1": "0111", "q2": "E", "M2": "", "F": "0111", "D0
related same_table: 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE
related same_tapes: 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE
mention FAMILIES.md: …| [`1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`](1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA/README.md) | open | Shift-overflow counter | T9 (4) | F02 |  |…
mention followup/deepmind-pairstack.md: …| `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` | 0-runs, separators 1..3, stride 1 | - | - | 11 | 6.5 |  |…
mention LEADS-50(5 Dec): …| 35 | 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE and 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA (family X) | Decode the epoch recursion (binary counters moving units in nested loops one level deeper each epoch) as a level map. | Twins, untouched since 8 Nov; a nested-loop recursion with fixed digits is the kind of structure the odometer/level tools close. | M |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
