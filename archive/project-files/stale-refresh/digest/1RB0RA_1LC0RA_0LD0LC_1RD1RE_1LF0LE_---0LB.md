# 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB

summary: The mirror image of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF, started one step later: its run is that machine's run with one extra 1 at the far wall; a halt needs an E-run, which has only happened at the wall. Accelerated run: no halt in 6.28e16 steps.
family field: particles in a 1010 sea, counter-like (fixed/sqrt); twin of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF  group: G05
verdict: The question is open. It is close to, but not the same as, the question for 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF. Mirrored and with its states renamed this machine is that one, started in that machine's state F; after its first step it runs that machine from a tape with one extra 1, and in the first 109 steps the two tapes stay equal except for that 1 at the end of the wall (C). Lean proves (kernel) that a halt needs an E-run (halt_needs_erun), the mirror of the other machine's D-run.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 6.28&middot;1016 steps (accelerated run, blocks of 4 and a back symbol) | [kernel] A halt needs an E-run | [trusted] The run of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF from a tape with one extra 1 | [heuristic] The analysis | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Open, as for the other machine.
explainer sections: ['shape', 'twin', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=2 depth=41 compression=55.3 family=None depths=[0, 0, 5, 5683, 2849, 3, 1, 1141, 3, 0, 9, 10, 0, 1, 678, 37, 0, 500, 7, 136, 38, 18, 65, 0, 109, 4, 3, 0, 21, 11, 4, 9, 24, 4, 7, 7, 0, 1, 6, 1, 1, 1]
auto-sweep.tsv: {'log10_steps': '12.851', 'macro_steps': '9422000', 'schedule': '4b@0,12b@9328000', 'result': 'open', 'prev_accel_log10': '16.798', 'prev_deepest_claim_log10': '16.8'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '10.12', 'macro': '952000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '10.13', 'macro_2': '964000', 'status_2': '-'}
order-splits.tsv: {'K': '2', 'back': '0', 'log10_steps_without': '8.60', 'log10_steps_with_order_splits': '8.56'}
drain-jumps.tsv: {'K': '2', 'back': '0', 'log10_steps_g_30s': '8.4', 'log10_steps_j_30s': '8.1', 'drain_jumps': '4', 'cycles_in_them': '1103'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '12325888', 'log10steps': '7.09', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '4b', 'sample': 'edge', 'macro': '831488', 'log10steps': '10.07', 'candidate_proofs': '3586', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '509', 'N': '7772430', 'left_seg': '2:10', 'right_seg': '1:0', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '0/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '0/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'inert: no halt even on uniform random bulk'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '4216', 'carries': '149', 'longest_carry': '16', 'letters': '175', 'four_grams': '421', 'out_conflicts_r0': '32', 'out_conflicts_r16': '0', 'in_conflicts_r0': '33', 'in_conflicts_r16': '11'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '121000000', 'log10_steps_15s': '14.031', 'status_15s': 'open', 'K_240s': '4b', 'macro_240s': '2798600000', 'log10_steps_240s': '16.798', 'status_240s': 'open'}
iqs-sweep.tsv: {'status': 'OVER_LOOPS', 'loops': '49973', 'sec': '4.562', 'nonzeros': '14_644', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '0', 'out_of_time': '12', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '11.21', 'w1_log10_5s': '10.24', 'w1_status': 'open', 'w2_log10_5s': '10.15', 'w2_status': 'open'}
drain-jumps-runlengths.tsv: {'K': '2', 'back': '0', 'macro': '946000', 'log10_steps': '8.4', 'order_jumps': '1105', 'back_to_back_runs': '5', 'mean_run': '221.00', 'max_run': '766', 'share_of_macro_in_order_jumps': '0.001', 'share_in_runs_ge4': '0.998', 'runs_of_doubling_rules': '5'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
related same_table: 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF
mention FAMILIES.md: …| [`1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`](1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/README.md) | open | Unknown | T94 (2) | F11 |  |…
mention followup/iterated-quick-sim.md: …| `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` | 10^15.38 (rleaccel.cpp, K 4) | 10^16.80 (K 4, back) |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
