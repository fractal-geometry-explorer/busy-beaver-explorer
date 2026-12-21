# 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB

summary: Words b = 1^6 0 and c = 1^5 0. In each round one b at the end of a run b^k becomes ten 1s of the block 1^m to its right (proved in Lean); when the run is empty the block 1^m is cut back into about m/6 copies of c and those into b's and 1s again, through several gadgets at the left end; the phase lengths grow irregularly.
family field:   group: Collatz-like (nested b/c counters)
verdict: The question is open. One round of a phase is proved in Lean for all sizes (round in lean/Rules.lean), and so are half a round for any left part and three shift rules. The conversions between phases go through several gadgets and are only described from simulation.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.32·1011 steps (accelerated run) | [heuristic] Growth shape: exp/sqrt | [kernel] One round of a phase | [kernel] Half a round, and the sweeps | [heuristic] Phases and conversions | [open] Does it halt from blank tape?
open claim: Not known. The halting transition is F0, and F is entered only from E reading a 0 (1LF), so a halt needs E to read a 0 with a 0 to its left. A round cannot do that, so a halt could only come during a conversion. The conversions have not been reduced to a map.
explainer sections: ['round', 'phases', 'open', 'shape']

external: {"tracker": {"class": "Quadratic Mess"}}
levgram: pass=False K=7 depth=62 compression=19.4 family=None depths=[0, 947, 10, 11, 273, 805, 793, 693, 429, 171, 4, 1, 6, 2, 0, 5, 3, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.894', 'macro_steps': '24679000', 'schedule': '8b3@0,12b2@6008000,12b2:o@9843000,12b2@22152000', 'result': 'open', 'prev_deepest_claim_log10': '11.1'}
affine-sweep.tsv: {'K': '5b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.36', 'macro': '1576000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.35', 'macro_2': '1532000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '615424', 'log10steps': '5.92', 'candidate_proofs': '3136', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '13933568', 'log10steps': '7.45', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '1/50', 'flip3': '15/50', 'unif': '50/50', 'iid': '38/50', 'markov': '31/50', 'lat1': '50/50', 'lat2': '50/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 3,4,5 never halt (lat1 100%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '163600000', 'log10_steps_15s': '9.449', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '6.228', 'nonzeros': '1_219', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '5', 'out_of_time': '7', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '5', 'sweep_back': '1', 'sweep_log10_30s': '7.89', 'w1_log10_5s': '7.43', 'w1_status': 'open', 'w2_log10_5s': '7.44', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
mention FAMILIES.md: …| [`1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB`](1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/README.md) | open | Quadratic Mess | - | F10 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
