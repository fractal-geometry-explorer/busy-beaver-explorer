# 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---

summary: Bouncer whose tape is a list of segments (10)^x M (10)^y 1, with a marker M = 0 or 000: the sweeps toggle the markers like the digits of a binary counter, each toggle moving material between the two halves of a segment.
family field: binary-counter-like bouncer with sliding digit markers (chaotic)  group: G10
verdict: Open. The tape is a list of segments, each with a two-state marker that toggles like a binary counter digit while shifting one pair of cells at a time; segment sizes run near powers of two (511, 1023, 2047, &hellip;). The left end grows only 69 cells in 109 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 2.48&times;1018 steps (exact macro run) | [trusted] No halt in the first 3.28&times;1057 steps (region-memo accelerator) | [heuristic] Growth shape: power/sqrt | [heuristic] The structure of the run | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. No closed rule set has been found; see the README for what a proof would need.
explainer sections: ['structure', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 2"}}
levgram: pass=False K=2 depth=43 compression=57.8 family=None depths=[0, 0, 4820, 2909, 1, 2407, 7, 1462, 1201, 7, 3, 1329, 4, 2, 300, 369, 1, 145, 8, 179, 73, 6, 1, 123, 5, 1, 15, 52, 3, 3, 5, 19, 4, 1, 3, 6, 3, 2, 0, 3, 1, 0, 0, 2]
auto-sweep.tsv: {'log10_steps': '12.221', 'macro_steps': '26037000', 'schedule': '2b@0,2b:a@9430000,2b@14055000,2b:a@18772000,2b@23511000', 'result': 'open', 'prev_deepest_claim_log10': '57.5'}
affine-sweep.tsv: {'K': '2b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '9.67', 'macro': '1434000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '9.74', 'macro_2': '1544000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '13365248', 'log10steps': '7.13', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '6137856', 'log10steps': '10.8', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '2:01', 'right_seg': '2:01', 'real': '0/1', 'flip1': '10/50', 'flip3': '20/50', 'unif': '33/50', 'iid': '37/50', 'markov': '4/50', 'lat1': '25/50', 'lat2': '31/50', 'lat3': '7/50', 'lat4': '7/50', 'lat5': '23/50', 'lat6': '7/50'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '5075', 'carries': '13', 'longest_carry': '4', 'letters': '17', 'four_grams': '75', 'out_conflicts_r0': '0', 'out_conflicts_r16': '0', 'in_conflicts_r0': '4', 'in_conflicts_r16': '0'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '152200000', 'log10_steps_15s': '13.711', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.233', 'nonzeros': '3_361', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '1', 'sweep_log10_30s': '10.96', 'w1_log10_5s': '9.94', 'w1_status': 'open', 'w2_log10_5s': '9.75', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 6, "date": "2026-11-19", "digits": 58, "lead": "328668", "orient": "mir", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 11}
related same_table: 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---
mention FAMILIES.md: …| [`1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---`](1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/README.md) | open | Skelet 1-like Class 2 | T80 (2) | F06 |  |…
mention DEEPMIND_NEIGHBOURS.md: …### 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- and 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---…
mention LEADS-50(5 Dec): …| 42 | 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- and 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- (tracker: Skelet 1-like Class 2) | Adapt busycoq's Sk1Class2_v4 TM12 method (composition of one-call segments; one boolean computation replacing checkpoints, a halting proof) rather than Sk1Class2_v2, which failed on a rule. | The class has a merged halting proof upstream with a different method from the te…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
