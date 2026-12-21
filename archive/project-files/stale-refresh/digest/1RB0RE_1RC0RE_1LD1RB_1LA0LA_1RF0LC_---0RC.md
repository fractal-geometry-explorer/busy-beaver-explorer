# 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC

summary: The tape is a string of short blocks of 1s whose lengths are digits, written one way (1, 1^2, 1^3) when the head is at the left end and another way (1^3, 1^7, 1^12, ...) when it is at the right end; the head keeps returning to the growing left end. Accelerated run: no halt in 2.83e9 steps.
family field: digit string in two encodings, swept from the left end  group: G13
verdict: The question is open. Lean proves no halt in the first 107 steps, the C simulator none in 109. The macro structure described below is observed in the simulation, not proved.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 2.83&middot;109 steps (accelerated run, blocks of 2 and a back symbol) | [heuristic] Growth shape: fixed/linear | [heuristic] Two encodings | [heuristic] Growth | [kernel] Shift rules, for every n | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. No macro rule has been proved for this machine yet; see the README's Later section for the next steps.
explainer sections: ['what', 'halt', 'phase2', 'shape']

external: {"tracker": {"class": "Spaghetti"}, "dm_stack": {"pr": 55, "commit": "2728c37", "date": "2 December 2026", "path": "Accelerations/StackReduction/M_1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_HHH0RC.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_HHH0RC.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "0190be4", "date": "3 December 2026", "identical": true}}}
levgram: pass=False K=1 depth=62 compression=2.4 family=None depths=[0, 752, 0, 2296, 1874, 367, 2, 1, 2, 2, 2, 0, 353, 367, 207, 1, 229, 0, 166, 0, 133, 2, 197, 3, 181, 0, 116, 0, 221, 2, 84, 0, 98, 1, 109, 0, 57, 0, 82, 0, 55, 1, 55, 0, 49, 0, 59, 0, 35, 0, 58, 0, 49, 0, 44, 0, 53, 0, 40, 0, 29, 0, 45]
auto-sweep.tsv: {'log10_steps': '7.998', 'macro_steps': '2157000', 'schedule': '6b3@0,12b@901000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.15', 'macro': '590000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.18', 'macro_2': '632000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '504832', 'log10steps': '5.7', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '7829504', 'log10steps': '7.25', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '6/50', 'flip3': '17/50', 'unif': '50/50', 'iid': '50/50', 'markov': '9/50', 'lat1': '49/50', 'lat2': '2/50', 'lat3': '8/50', 'lat4': '4/50', 'lat5': '6/50', 'lat6': '4/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '21600000', 'log10_steps_15s': '8.651', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '32197', 'sec': '8.001', 'nonzeros': '979', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '1', 'out_of_time': '11', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.26', 'w1_log10_5s': '7.28', 'w1_status': 'open', 'w2_log10_5s': '7.38', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"L": {"side": "L", "q": "D", "M": "", "E": "01", "D1": "10", "q2": "C", "M2": "", "F": "11", "D0": "11", "cnt": 213246, "nmax": 6}}, "family": "F11"}
mention FAMILIES.md: …| [`1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC`](1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC/README.md) | open | Spaghetti | - | F11 |  |…
mention SPAGHETTI_CROSSINGS.md: …| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | 2380 / 38876 / 35651 | 2380 / 14110 / 12982 | 36 / 530 / 329 | 2^5 | 2^6 |…
mention followup/warm-history-ngram.md: …| 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC | `RWL_mod` |…
mention followup/invariant-transfer.md: …1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC, 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE, 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC and…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
