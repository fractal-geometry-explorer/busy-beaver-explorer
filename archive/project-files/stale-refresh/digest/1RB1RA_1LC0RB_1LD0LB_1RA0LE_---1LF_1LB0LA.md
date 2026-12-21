# 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA

summary: Phases in which a zero block z becomes about 3z/2 (z = 4k+1 gives 6k+1, z = 4k+3 gives 6k+7), while a stack of blocks on its left records z mod 4; the stack is rewritten only near its right end, and 900 phases (about 10^319 steps, reduced simulation) show no halt; open. Deepest run so far: no halt in 2.16&middot;10<sup>163,946</sup> steps (region-memo accelerator).
family field: Collatz-like (3z/2) phases with a growing block stack  group: G07
verdict: The question is open. The run is a sequence of phases whose length grows by a factor of about 9/4 each time, driven by a Collatz-like map z &rarr; about 3z/2 on one zero block. Simulating the phases with a reduced (small stand-in) zero block, no halt occurs in the first 900 phases, roughly 10319 steps; that reduction is checked against full simulation for the first 25 phases but not proved.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: fixed/sqrt | [kernel] The sweep rule | [trusted] Phases match direct simulation | [heuristic] No halt in the first 742 phases (about 10264 steps) | [kernel] The sweep rule | [trusted] Phases match direct simulation | [heuristic] No halt in the first 742 phases (about 10264 steps) | [kernel] The sweep rule | [trusted] Phases match direct simulation | [trusted] No halt in the first 2.16&times;10163946 steps (region-memo accelerator) | [heuristic] No halt in the first 900 phases (about 10319 steps) | [open] Does it halt from blank tape?
open claim: Not known. Halting needs state C on a 0 with 0 1 to its left. It would have to come from a phase end that walks unusually deep into the stack; no phase end has rewritten more than the last 7 blocks (106 cells) of it, and its first 60 cells have not changed since phase 5.
explainer sections: ['phases', 'stack', 'far', 'shape']

external: {"tracker": {"class": "Bell-like"}}
families.json: R15 Collatz-like maps and cryptids (parked) {"m": "1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA", "id": 55074, "st": "open", "tc": "Bell-like", "old": "F04", "set": "T296", "set_size": 1, "folder": "holdouts/1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA", "pr": [], "map": false, "dm": ""}
levgram: pass=False K=2 depth=9 compression=118.7 family=R15 depths=[0, 26, 5592, 24, 35, 9, 0, 4, 0, 4]
auto-sweep.tsv: {'log10_steps': '44052.489', 'macro_steps': '5736000', 'schedule': '2b3@0', 'result': 'open', 'prev_deepest_claim_log10': '163946.3'}
collatz-rules.tsv: {'K': '6b', 'log10_steps_30s_without': '20184.7', 'log10_steps_30s_with': '19424.0', 'collatz_rules': '18', 'collatz_jumps': '756', 'rules_checked_direct': '10', 'instances_checked': '50', 'mismatches': '0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '3863.53', 'macro': '358000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '3618.06', 'macro_2': '336000', 'status_2': '-'}
order-splits.tsv: {'K': '2', 'back': '3', 'log10_steps_without': '28659.65', 'log10_steps_with_order_splits': '31438.02'}
drain-jumps.tsv: {'K': '2', 'back': '3', 'log10_steps_g_30s': '29012.2', 'log10_steps_j_30s': '27909.9', 'drain_jumps': '0', 'cycles_in_them': '0'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '1483776', 'log10steps': '224.08', 'candidate_proofs': '8', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '6564864', 'log10steps': '20209.73', 'candidate_proofs': '7', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '1:0', 'right_seg': '1:1', 'real': '0/1', 'flip1': '5/50', 'flip3': '9/50', 'unif': '22/50', 'iid': '34/50', 'markov': '0/50', 'lat1': '40/50', 'lat2': '25/50', 'lat3': '27/50', 'lat4': '35/50', 'lat5': '15/50', 'lat6': '11/50', 'raw_signals': 'order: markov never halts but iid does (68%)'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '2832', 'carries': '22', 'longest_carry': '6', 'letters': '31', 'four_grams': '79', 'out_conflicts_r0': '5', 'out_conflicts_r16': '0', 'in_conflicts_r0': '5', 'in_conflicts_r16': '2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '4794', 'log10_steps_15s': '37.422', 'status_15s': 'overflow'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.345', 'nonzeros': '10_259', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '3', 'out_of_time': '3', 'hung': '0', 'no_seed': '6', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '12483.90', 'w1_log10_5s': '4990.87', 'w1_status': 'open', 'w2_log10_5s': '6291.13', 'w2_status': 'open'}
drain-jumps-runlengths.tsv: {'K': '2', 'back': '3', 'macro': '1924000', 'log10_steps': '29012.2', 'order_jumps': '37714', 'back_to_back_runs': '21040', 'mean_run': '1.79', 'max_run': '12', 'share_of_macro_in_order_jumps': '0.020', 'share_in_runs_ge4': '0.223', 'runs_of_doubling_rules': '21040'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F04"}
regaccel: {"K": 6, "date": "2026-11-21", "digits": 163947, "lead": "216578", "orient": "mir", "result": "running", "seconds": 3601, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 5}
mention FAMILIES.md: …| [`1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`](1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/README.md) | open | Bell-like | - | F04 |  |…
mention followup/wall-capacity.md: …## 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA: the technique fails, because the halting branch is reachable…
mention followup/order-splits.md: …| `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA` (K = 2, 3 back) | 10^28,660 | 10^31,438 |…
mention LEADS-50(5 Dec): …| 43 | 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA | Prove in Lean that only z mod 4 and the stack matter (the "reduced stand-in zero block" used for the 900-phase run), making the 10^319 bound a checked claim and letting phases run with symbolic z. | The reduction is checked against full simulation for 25 phases only; proving it is short and turns a comput…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
