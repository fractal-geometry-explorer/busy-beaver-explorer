# 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF

summary: Rewrites a tape of 110 and 1111 words in an irregular way; grows about 100 cells per tenfold time. Accelerated run: no halt in 9.33e9 steps.
family field: chaotic tape of 110 and 1111 words  group: G13
verdict: The question is open. Lean proves no halt in the first 10,000 steps by the kernel alone and in the first 107 with native_decide; the C simulator finds no halt in the first 1010 steps. Where a halt would come from. The machine halts only in state B reading 1, and B is entered only from A reading 0 and stepping right (1RB). In the first 108 steps that happens 3,447,235 times and B always reads a 0. Why it is hard. No counter or repeating cycle has shown up: macro machines with blocks of 2 to 6 cells do not compress the run (with blocks of k cells, about one macro step per k steps), and the contents of the tape look irregular. A finite-automaton invariant (CTL) with windows of up to 8 cells does not close. A proof would need an invariant that captures why the halting pattern never forms, and none is known.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 9.33&middot;109 steps (accelerated run, blocks of 2 and a back symbol) | [trusted] Slow, irregular growth | [trusted] The halting pattern never forms | [heuristic] No macro structure found | [heuristic] Growth shape: fixed/power | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The run looks chaotic on a slowly growing tape; no structure that would rule out the halting pattern has been found.
explainer sections: ['look', 'halt', 'shape', 'related-machines']

external: {"tracker": {"class": "Counter Class 2"}}
levgram: pass=False K=1 depth=63 compression=1.2 family=None depths=[0, 1, 1, 4, 2, 34, 2, 36, 2, 3, 2, 3, 3, 33, 2, 2, 4, 4, 1, 0, 4, 1, 1, 30, 2, 1, 4, 5, 2, 2, 2, 1, 1, 7, 2, 3, 1, 3, 4, 2, 1, 2, 1, 3, 2, 2, 1, 7, 0, 1, 2, 4, 2, 6, 1, 1, 7, 4, 0, 4, 0, 2, 0, 3]
auto-sweep.tsv: {'log10_steps': '7.711', 'macro_steps': '1782000', 'schedule': '8b2@0,8b3@761000,8b3:a@1415000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.44', 'macro': '402000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.38', 'macro_2': '350000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '1385472', 'log10steps': '6.19', 'candidate_proofs': '866', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '11889664', 'log10steps': '7.65', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '445', 'N': '5940750', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '14/50', 'flip3': '31/50', 'unif': '50/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '50/50', 'lat2': '50/50', 'lat3': '49/50', 'lat4': '50/50', 'lat5': '39/50', 'lat6': '47/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '121400000', 'log10_steps_15s': '8.694', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.95', 'nonzeros': '120', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '9', 'out_of_time': '1', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '0', 'sweep_log10_30s': '6.70', 'w1_log10_5s': '6.91', 'w1_status': 'open', 'w2_log10_5s': '6.97', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "F", "M": "", "E": "1", "D1": "10", "q2": "F", "M2": "", "F": "0", "D0": "00", "cnt": 1376425, "nmax": 23}}, "family": "F08"}
related same_table: 1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA
mention FAMILIES.md: …| [`1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF`](1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/README.md) | open | Counter Class 2 | T30 (3) | F08 |  |…
mention followup/pattern-counts.md: …1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA, 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF) halt from every…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
