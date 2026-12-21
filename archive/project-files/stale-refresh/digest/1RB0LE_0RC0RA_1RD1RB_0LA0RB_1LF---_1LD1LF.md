# 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF

summary: Bouncer whose two sides are sequences of units: on the right, runs (01)^k separated by single 0s with k almost always 3, 12 or 21 (k = 9, 18 near the end), on the left, units 000 (110100)^k 110 (010011)^j 01 with k, j in {3, 6} and {4, 7}; the sequences show no period and look like the output of a substitution. No regime proved yet. Accelerated run: no halt in 2.89e10 steps.
family field: bouncer writing irregular sequences of units  group: G08
verdict: The question is open. Lean proves the halting configurations and no halt in the first 107 steps. The unit structure below is observed in simulations, not proved. No halt in the first 109 steps.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 2.89&middot;1010 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] Growth shape: sqrt/sqrt | [trusted] A never reads 1 with a 1 to its left (so far) | [heuristic] Two sequences of units | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. The unit sequences look like the fixed point of a substitution, generated one unit per sweep near each end; a proof would need that substitution (how the run at the right end is cut into units, and what decides between 3, 12 and 21), and then a check that the head's passes over the units never produce 1 A&gt;1.
explainer sections: ['halt', 'right', 'left', 'shape']

external: {"tracker": {"class": "Unknown"}, "deepmind": {"kind": "acceleration", "path": "Accelerations/M_1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LFHHH_1LD1LF.lean", "how": "Transducer"}}
levgram: pass=False K=1 depth=63 compression=1.3 family=None depths=[0, 0, 0, 855, 0, 0, 8, 1, 0, 1, 0, 98, 0, 1, 0, 429, 1, 0, 327, 0, 0, 0, 0, 333, 0, 0, 1, 3, 0, 0, 288, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 2, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.356', 'macro_steps': '14352000', 'schedule': '6b@0,12b2@11524000,12b2:o@13476000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.17', 'macro': '1056000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.12', 'macro_2': '948000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '12137472', 'log10steps': '7.08', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '11999232', 'log10steps': '7.4', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '506', 'N': '7681080', 'left_seg': '2:01', 'right_seg': '1:0', 'real': '0/1', 'flip1': '45/50', 'flip3': '47/50', 'unif': '50/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '50/50', 'lat2': '50/50', 'lat3': '50/50', 'lat4': '50/50', 'lat5': '50/50', 'lat6': '50/50'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '3952', 'carries': '38', 'longest_carry': '8', 'letters': '49', 'four_grams': '139', 'out_conflicts_r0': '1', 'out_conflicts_r16': '2', 'in_conflicts_r0': '6', 'in_conflicts_r16': '3'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '119800000', 'log10_steps_15s': '9.231', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '4.523', 'nonzeros': '819', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.77', 'w1_log10_5s': '7.34', 'w1_status': 'open', 'w2_log10_5s': '7.19', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
mention FAMILIES.md: …| [`1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`](1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF/README.md) | open | Unknown | - | F11 | DeepMind: acceleration |…
mention followup/lap-carry-transducers.md: …| 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF, 1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB | 38 and 77 carries from the left end with each-return laps; grows with full sweeps |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
