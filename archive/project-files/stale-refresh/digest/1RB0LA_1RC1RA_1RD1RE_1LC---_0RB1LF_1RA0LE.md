# 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE

summary: Sweeps that turn blocks 1^(4m+2) into alternations 1 0 1 ... separated by gaps 0^(4j+2) and back; halting needs a parity break (A meeting an odd gap or B an even one), never seen in 3·10^9 steps.
family field: blocks of 4m+2 ones, irregular digits  group: G11
verdict: The question is open. The machine halts exactly from C&gt; 0 1 (both directions proved in Lean); the moves before it are fixed, so it halts exactly when, moving right, B meets 0 0 1 or A meets 0 0 0 1 (the runs from these to the halt are proved in Lean; that there is no other way in rests on the table: Lean lists every configuration two steps before a halt, B&gt; 0 0 1 and 0 D&gt; 0, and the second cannot occur because D is entered only from C, which writes a 1 and moves right). Counting every time the head moves right from a 1 onto a 0 over 3·109 steps: A always finds a single 0 or a run of 0s of even length, B a single 0 or a run of odd length (293 million and 145 million times). Halting is a break of this parity law, which nothing has broken; no proof of the law has been found.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/exp | [kernel] The halting context | [kernel] Shift rules | [trusted] No halt in the first 20,000,000,000 steps | [trusted] Near misses | [heuristic] Growth | [kernel] Four more halting contexts | [trusted] The gap-parity law | [trusted] No small finite-automata certificate | [heuristic] The shape of the tape | [open] Does it halt from blank tape?
open claim: Is the gap-parity law an invariant? A proof would be a closed language that keeps the gap lengths mod 4 and the arrival state together; it must also cover the two ends of the tape, which do not follow the pattern of the middle.
explainer sections: ['shape', 'ends', 'halt', 'blocks', 'open', 'sweeps', 'parity']

external: {"tracker": {"class": "Counter Class 2"}}
levgram: pass=False K=1 depth=63 compression=1.2 family=None depths=[0, 1, 0, 3, 1, 34, 4, 33, 0, 3, 1, 2, 7, 27, 5, 1, 0, 4, 1, 2, 3, 2, 9, 34, 1, 1, 0, 5, 1, 8, 2, 1, 2, 2, 3, 3, 0, 5, 3, 0, 3, 1, 1, 2, 3, 2, 0, 3, 1, 1, 2, 4, 6, 5, 0, 0, 0, 10, 2, 4, 0, 2, 0, 6]
auto-sweep.tsv: {'log10_steps': '7.849', 'macro_steps': '1935000', 'schedule': '8b3@0,8b3:o@685000,8b3@1303000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.76', 'macro': '540000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.76', 'macro_2': '544000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '1011712', 'log10steps': '6.05', 'candidate_proofs': '1079', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '10927104', 'log10steps': '7.59', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '455', 'N': '6210750', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '15/50', 'flip3': '29/50', 'unif': '50/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '50/50', 'lat2': '50/50', 'lat3': '46/50', 'lat4': '50/50', 'lat5': '43/50', 'lat6': '48/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '116000000', 'log10_steps_15s': '8.703', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.867', 'nonzeros': '70', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '8', 'out_of_time': '2', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '6.85', 'w1_log10_5s': '6.88', 'w1_status': 'open', 'w2_log10_5s': '7.05', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "A", "M": "", "E": "1", "D1": "10", "q2": "A", "M2": "", "F": "0", "D0": "00", "cnt": 387224, "nmax": 21}}, "family": "F08"}
mention FAMILIES.md: …| [`1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE`](1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/README.md) | open | Counter Class 2 | T30 (3) | F08 |  |…
mention followup/pattern-counts.md: …machine depends on. Three machines of one table (1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE,…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
