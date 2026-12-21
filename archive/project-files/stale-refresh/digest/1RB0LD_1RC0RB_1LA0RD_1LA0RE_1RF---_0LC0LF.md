# 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF

summary: A binary counter (digits 1100/1110) left of a fixed cell (A on cell 22) gets 1 at every visit, while each visit crosses a fixed word to a hierarchical counter on the right; 31 rules proved cover 44.7% of the events; D never meets 11 (every halt passes through it, from the table) in 3·10^9 steps. Accelerated run: no halt in 2.37e10 steps.
family field: two-ended counter, (10)^n left / 110 digits right  group: G11
verdict: The question is open. At every visit to cell 22 (state A) the binary counter on its left gets 1; the head then crosses a fixed word 1100 1010 (1001010)^a and changes a counter of 3-cell digits further right, by a deeper change the more digits the left carry ran over. 31 event rules are proved in Lean for every size (44.7% of the 13.8 million events in 3&middot;109 steps). Every halt passes through D&gt; 1 1 (from the table; Lean proves the halt from there), which never occurs in 3&middot;109 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/power | [kernel] The halt from the halting context | [kernel] Shift rules | [trusted] No halt in the first 20,000,000,000 steps | [trusted] No halt in the first 2.37&middot;1010 steps (accelerated run, blocks of 4 and a back symbol) | [trusted] Near misses | [heuristic] Growth | [kernel] 31 event rules for every size | [trusted] Coverage: 44.7% of the events | [trusted] D never meets 1 1 | [open] Does it halt from blank tape?
open claim: Not known. D reads a 1 only at the second 1 of a word like 110 or at a lone 1, so far always followed by a 0; whether that always holds depends on the counter in the middle, whose rule is not found.
explainer sections: ['shape', 'engine', 'coverage', 'halt', 'open']

external: {"tracker": {"class": "Shift-overflow counter"}}
levgram: pass=False K=1 depth=63 compression=1.1 family=None depths=[0, 4, 42, 6, 13, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 2, 0, 0, 0, 1, 2, 0, 0, 1, 0, 2, 0, 0, 1, 1, 0, 1, 1, 2, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.053', 'macro_steps': '1954000', 'schedule': '8b3@0,12b2@641000,10b3@1208000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.01', 'macro': '770000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.99', 'macro_2': '738000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '982016', 'log10steps': '6.0', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '9410560', 'log10steps': '7.31', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '257', 'N': '2000000', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '2/50', 'flip3': '10/50', 'unif': '50/50', 'iid': '45/50', 'markov': '16/50', 'lat1': '41/50', 'lat2': '3/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '1/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 3,4 never halt (lat1 82%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '115200000', 'log10_steps_15s': '9.153', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.903', 'nonzeros': '78', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '9', 'out_of_time': '3', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '7.74', 'w1_log10_5s': '7.17', 'w1_status': 'open', 'w2_log10_5s': '7.30', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "two counters, head bouncing between them", "best": {"L": {"side": "L", "q": "A", "M": "1", "E": "0", "D1": "0111", "q2": "B", "M2": "0", "F": "1", "D0": "0110", "cnt": 1130189, "nmax": 13}, "R": {"side": "R", "q": "B", "M": "0", "E": "00", "D1": "010", "q2": "A", "M2": "1", "F": "10", "D0":
mention FAMILIES.md: …| [`1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF`](1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF/README.md) | open | Shift-overflow counter | - | F02 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
