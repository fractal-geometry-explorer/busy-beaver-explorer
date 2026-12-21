# 1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF

summary: The table of 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB mirrored and renamed, started in that machine's state E: the same bouncer over 1^8 00 / (011)^3 0 with gliders from the gun at the right end to a slowly growing left end.
family field: Glider collider (mirror image of 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB, other start state)  group: G01
verdict: The question is open. The transition table is the mirror image of the holdout 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB's with the states renamed (A,B,C,D,E,F of that machine are C,D,E,F,A,B here), so the run is that machine's dynamics started in its state E. It shows the same glider system, mirrored: a gun at the right end, a slowly growing structure at the left end.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 5.32&times;1019 steps (exact macro run) | [trusted] Same table as 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB, mirrored | [kernel] The two sweeps over the background | [trusted] The left end grows in rare events | [heuristic] Gliders, merges and a counter | [heuristic] Growth shape: exp/sqrt | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. Next step: Analyse 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB first; the glider catalogue and its rules carry over by the mirror symmetry.
explainer sections: ['mirror', 'gliders', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}}
levgram: pass=False K=1 depth=63 compression=6.8 family=None depths=[0, 3359, 9961, 3328, 31, 27, 2, 0, 24, 28, 0, 25, 0, 48, 0, 2, 23, 23, 0, 25, 1, 43, 0, 1, 19, 23, 1, 23, 1, 37, 0, 3, 17, 21, 0, 18, 2, 39, 0, 2, 17, 19, 2, 20, 0, 35, 1, 2, 16, 16, 3, 18, 1, 33, 0, 2, 15, 19, 0, 16, 3, 29, 0, 3]
auto-sweep.tsv: {'log10_steps': '11.364', 'macro_steps': '12137000', 'schedule': '8b2@0,10b@10351000,10b:o@11425000', 'result': 'open', 'prev_deepest_claim_log10': '19.7'}
affine-sweep.tsv: {'K': '5b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.46', 'macro': '1540000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.39', 'macro_2': '1308000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '844800', 'log10steps': '5.95', 'candidate_proofs': '14', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '13103104', 'log10steps': '7.44', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '11/50', 'flip3': '29/50', 'unif': '50/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '49/50', 'lat2': '50/50', 'lat3': '40/50', 'lat4': '50/50', 'lat5': '49/50', 'lat6': '41/50'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '7721', 'carries': '68', 'longest_carry': '16', 'letters': '75', 'four_grams': '151', 'out_conflicts_r0': '13', 'out_conflicts_r16': '1', 'in_conflicts_r0': '13', 'in_conflicts_r16': '2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '168400000', 'log10_steps_15s': '9.623', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '42583', 'sec': '8.001', 'nonzeros': '894', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '5', 'sweep_back': '1', 'sweep_log10_30s': '8.06', 'w1_log10_5s': '7.57', 'w1_status': 'open', 'w2_log10_5s': '7.73', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 6, "date": "2026-11-19", "digits": 9, "lead": "125320", "orient": "mir", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 44}
related same_table: 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB
mention FAMILIES.md: …| [`1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF`](1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF/README.md) | open | Skelet 1-like Class 1 | T72 (2) | F06 |  |…
mention LEADS-50(5 Dec): …| 37 | 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB and 1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF | Mirror pair (same bouncer over 1^8 00 / (011)^3 0 with gliders): tabulate glider creation, speeds and merges into a particle model and check it against the run. | One machine up to start state; a particle model is a reduced system the shared screens can take. Untouched since 8 Nov. | M |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
