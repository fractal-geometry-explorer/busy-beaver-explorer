# 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF

summary: The tape is a sea of 1010 carrying a dozen particles that a 2-bit gadget at the left end pushes around like a counter with carries; a halt needs a D-run, and D-runs have only happened when a rare trip reached the wall at the right end. Deepest run so far: no halt in 2.79&middot;10<sup>21</sup> steps (region-memo accelerator).
family field: particles in a 1010 sea, counter-like (fixed/sqrt)  group: G05
verdict: The question is open. Lean proves (kernel) that a halt needs a D-run (halt_needs_drun) and proves exact cycle rules of the particle dynamics (cycleP, for all values of their parameters). In the run, D-runs happened only four times, all in the first 2.4&middot;106 steps and all at the wall at the right end. No halt in the first 1011 steps (C); the twin 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB runs the same tape with one extra 1 at the wall.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] A halt needs a D-run | [kernel] One cycle with a P particle first | [trusted] No halt in the first 1011 steps | [trusted] Only four D-runs in 109 steps, all at the wall | [trusted] The twin runs the same tape plus one 1 | [heuristic] Particles and their speeds | [trusted] Regular-language deciders tried (F11) | [trusted] No halt in the first 2.79&times;1021 steps (region-memo accelerator) | [trusted] No halt in the first 6.48&middot;1016 steps (accelerated run, blocks of 4 and a back symbol) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Open. It would need a trip of the head that reaches the wall and finds it in a shape where the D-run ends on 00. An exact macro machine for the particles is the next step.
explainer sections: ['shape', 'sea', 'cycle', 'particles', 'halt', 'twin', 'proved', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=2 depth=41 compression=55.1 family=None depths=[0, 1, 3, 5684, 2849, 3, 1, 1141, 3, 0, 9, 10, 0, 1, 678, 37, 0, 500, 7, 136, 39, 17, 64, 1, 109, 4, 3, 0, 20, 10, 6, 9, 24, 4, 7, 7, 0, 1, 6, 1, 1, 1]
auto-sweep.tsv: {'log10_steps': '12.585', 'macro_steps': '12726000', 'schedule': '4b@0', 'result': 'open', 'prev_accel_log10': '16.812', 'prev_deepest_claim_log10': '21.4'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '10.08', 'macro': '852000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '10.09', 'macro_2': '874000', 'status_2': '-'}
order-splits.tsv: {'K': '2', 'back': '0', 'log10_steps_without': '8.44', 'log10_steps_with_order_splits': '8.86'}
drain-jumps.tsv: {'K': '2', 'back': '0', 'log10_steps_g_30s': '8.5', 'log10_steps_j_30s': '8.6', 'drain_jumps': '3', 'cycles_in_them': '1097'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '13172736', 'log10steps': '7.12', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '4b', 'sample': 'edge', 'macro': '816128', 'log10steps': '10.07', 'candidate_proofs': '3448', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '512', 'N': '7864320', 'left_seg': '1:0', 'right_seg': '2:10', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '0/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '0/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'inert: no halt even on uniform random bulk'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '4216', 'carries': '151', 'longest_carry': '16', 'letters': '177', 'four_grams': '421', 'out_conflicts_r0': '32', 'out_conflicts_r16': '0', 'in_conflicts_r0': '34', 'in_conflicts_r16': '11'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '126400000', 'log10_steps_15s': '14.062', 'status_15s': 'open', 'K_240s': '4b', 'macro_240s': '2827800000', 'log10_steps_240s': '16.813', 'status_240s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '4.901', 'nonzeros': '1_793', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '0', 'out_of_time': '12', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '11.20', 'w1_log10_5s': '10.24', 'w1_status': 'open', 'w2_log10_5s': '10.21', 'w2_status': 'open'}
drain-jumps-runlengths.tsv: {'K': '2', 'back': '0', 'macro': '904000', 'log10_steps': '8.5', 'order_jumps': '1099', 'back_to_back_runs': '4', 'mean_run': '274.75', 'max_run': '766', 'share_of_macro_in_order_jumps': '0.001', 'share_in_runs_ge4': '0.998', 'runs_of_doubling_rules': '4'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
regaccel: {"K": 4, "date": "2026-11-21", "digits": 22, "lead": "279058", "orient": "fwd", "result": "running", "seconds": 3600, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 16}
related same_table: 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB
mention FAMILIES.md: …| [`1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF`](1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/README.md) | open | Unknown | T94 (2) | F11 |  |…
mention followup/iterated-quick-sim.md: …| `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` | 10^12.54 (rleaccel.cpp, K 4) | 10^16.81 (K 4, back) |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
