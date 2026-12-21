# 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---

summary: A long bouncer over a 1010… background growing to the right (fastest of the batch), with a nearly frozen left end that is reached rarely and grows by single cells; defects (00, 11) sit in the background; open.
family field: bouncer over a 10 background with a defect gas  group: G10
verdict: The question is open. A long bouncer over a 1010… background growing to the right (fastest of the batch), with a nearly frozen left end that is reached rarely and grows by single cells; defects (00, 11) sit in the background; open. Lean proves no halt in the first 107 steps (the first 10,000 by the kernel alone), 12 shift rules of the sweeps; the rest of the description below is observation of the run, marked as such.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 9.30&times;1017 steps (exact macro run) | [heuristic] Growth shape: power/sqrt | [kernel] 12 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer over a 10 background with a defect gas | [kernel] 12 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [trusted] No halt in the first 2.41&times;1022 steps (region-memo accelerator) | [heuristic] Macro structure: bouncer over a 10 background with a defect gas | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. F reading 1 halts; in the 5-cell closed language with 0101x/01001 on the left and 10… on the right.
explainer sections: ['structure', 'halting', 'proved', 'later', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}}
levgram: pass=False K=2 depth=63 compression=1326.6 family=None depths=[0, 603278, 275, 670880, 264642, 200, 181977, 127302, 91, 151639, 101683, 38, 33632, 14495, 36, 13705, 26133, 27, 40000, 15530, 36, 1024, 991, 13, 701, 1359, 12, 1388, 1068, 15, 5567, 4756, 5, 49, 1812, 16, 1825, 5742, 6, 5685, 6, 3, 1328, 1324, 2, 6, 1262, 6, 1532, 282, 4, 314, 315, 3, 4, 1613, 7, 2647, 1046, 0, 4, 4, 2, 4]
auto-sweep.tsv: {'log10_steps': '13.292', 'macro_steps': '26508000', 'schedule': '2@0,6@17316000', 'result': 'open', 'prev_deepest_claim_log10': '22.4'}
affine-sweep.tsv: {'K': '2', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '10.39', 'macro': '1216000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '10.38', 'macro_2': '1166000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14525440', 'log10steps': '7.16', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '4997120', 'log10steps': '11.91', 'candidate_proofs': '2689', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '2:10', 'right_seg': '2:01', 'real': '0/1', 'flip1': '11/50', 'flip3': '30/50', 'unif': '50/50', 'iid': '49/50', 'markov': '23/50', 'lat1': '50/50', 'lat2': '50/50', 'lat3': '50/50', 'lat4': '50/50', 'lat5': '50/50', 'lat6': '49/50'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '5237', 'carries': '18', 'longest_carry': '6', 'letters': '22', 'four_grams': '81', 'out_conflicts_r0': '3', 'out_conflicts_r16': '0', 'in_conflicts_r0': '5', 'in_conflicts_r16': '1'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2', 'macro_15s': '142000000', 'log10_steps_15s': '14.689', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.571', 'nonzeros': '49_278', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '0', 'sweep_log10_30s': '11.91', 'w1_log10_5s': '10.48', 'w1_status': 'open', 'w2_log10_5s': '10.40', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 4, "date": "2026-11-19", "digits": 23, "lead": "241987", "orient": "mir", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 159}
related same_table: 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---, 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB
mention FAMILIES.md: …| [`1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---`](1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/README.md) | open | Skelet 1-like Class 1 | T28 (3) | F06 |  |…
mention followup/lap-carry-transducers.md: …| 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA--- | 18 carries from the right end with each-return laps; it makes no full sweeps in 2·10^7 steps |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
