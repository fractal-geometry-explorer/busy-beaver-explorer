# 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---

summary: A base-5 counter: the tape is runs of the block 1000 split by walls that each cycle through five shapes; a bouncer sweeps from the left end to the first wall, walls drift right and merge, and the right end grows only when every digit overflows. Deepest run so far: no halt in 1.66&middot;10<sup>248</sup> steps (region-memo accelerator).
family field: wall counter (base 5, drifting walls)  group: G02
verdict: The question is open. The machine is a base-5 counter written as walls in a sea of 1000 blocks (described below; its one-sweep and carry rules are proved in Lean). It can halt only during a rare event, the merger of two walls; every merger type tried symbolically (both walls in any of their six shapes, 0 to 2 blocks apart) ends without halting, and the C simulator finds no halt in the first 1010 steps. A proof would have to cover every merger and edge event; that has not been done.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [kernel] The sweep and carry rules | [trusted] No halt in the first 1010 steps | [trusted] Where F comes in | [trusted] The mergers tried end without a halt | [trusted] n-gram CPS fails | [trusted] No halt in the first 1.66&times;10248 steps (region-memo accelerator) | [trusted] No halt in the first 2.62&middot;1016 steps (accelerated run, blocks of 4 and a back symbol) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. It would halt only if some merger of walls (or edge event) put E on a 1 followed by a 1. The mergers tried never do, which suggests it never halts; a proof needs a closed description of every configuration between samples (a regular language over walls and gaps), which is the next thing to try.
explainer sections: ['walls', 'sweeps', 'mergers', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}}
families.json: R01 Base-5 marker counter on one five-state core (F05) {"m": "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---", "id": 134083, "st": "open", "tc": "Skelet 1-like Class 1", "old": "F05", "set": "T1", "set_size": 40, "folder": "holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---", "pr": [], "map": false, "dm": ""}
levgram: pass=True K=4 depth=13 compression=49.8 family=R01 depths=[0, 6, 4394, 2636, 1935, 2475, 807, 636, 187, 71, 33, 11, 2, 4]
auto-sweep.tsv: {'log10_steps': '11.437', 'macro_steps': '4001000', 'schedule': '8@0,8b3@2705000,8b3:s@3215000', 'result': 'open', 'prev_accel_log10': '16.419', 'prev_deepest_claim_log10': '248.2'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '9.60', 'macro': '380000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '9.62', 'macro_2': '388000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '10020864', 'log10steps': '7.05', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '4b', 'sample': 'edge', 'macro': '1346560', 'log10steps': '10.78', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '505', 'N': '7650750', 'left_seg': '2:01', 'right_seg': '4:0010', 'real': '0/1', 'flip1': '0/50', 'flip3': '1/50', 'unif': '31/50', 'iid': '20/50', 'markov': '0/50', 'lat1': '30/50', 'lat2': '28/50', 'lat3': '8/50', 'lat4': '0/50', 'lat5': '13/50', 'lat6': '4/50', 'raw_signals': 'lattice: defects on lattice mod 4 never halt (lat1 60%); order: markov never halts but iid does (40%)'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '6800', 'carries': '22', 'longest_carry': '8', 'letters': '29', 'four_grams': '79', 'out_conflicts_r0': '3', 'out_conflicts_r16': '1', 'in_conflicts_r0': '3', 'in_conflicts_r16': '0'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4', 'macro_15s': '73600000', 'log10_steps_15s': '13.709', 'status_15s': 'open', 'K_240s': '4b', 'macro_240s': '847400000', 'log10_steps_240s': '16.420', 'status_240s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.686', 'nonzeros': '8_319', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '10.72', 'w1_log10_5s': '9.77', 'w1_status': 'open', 'w2_log10_5s': '9.63', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F05"}
regaccel: {"K": 4, "date": "2026-11-20", "digits": 249, "lead": "166931", "orient": "fwd", "result": "running", "seconds": 3600, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 19}
related same_table: 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---, 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---
mention REDUCED_EQUIVALENCE_SCREEN.md: …the R15 pair, and the F05 family (`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` and its relatives, listed in…
mention EQUIVALENCES.md: …| F | `1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | fail at 1 (BB) | 0 |…
mention FAMILIES.md: …| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 |  |…
mention followup/iterated-quick-sim.md: …| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | 10^16.08 (rleaccel.cpp, K 4) | 10^16.42 (K 4, back) |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
