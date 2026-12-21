# 1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---

summary: Two long blocks of ones on the right trade cells, 4 gained for every 3 lost per round trip, so the run is a Collatz-like map n → about 4n/3 (offset set by n mod 3 and a short left-end word); the halting question is not reduced yet.
family field: Collatz-like 4n/3 map + prefix  group: G02
verdict: The question is open. The tape is a short word at the left and two big blocks of ones; each round trip moves 3 ones out of one block and 4 into the other, so each regime multiplies the count by about 4/3. Lean proves the 35 one-cycle rules used on the run to 1015 steps; the accelerated run reaches 1040 steps without a halt.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/sqrt | [kernel] The cycle rules | [trusted] No halt up to 1040 steps | [trusted] No halt in the first 7.27&times;10112352 steps (region-memo accelerator) | [heuristic] The 4/3 map | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Open. The end-of-regime rule (what the remainder mod 3 does to the left-end word) is not worked out, so the halting condition (F reading 1) is not yet reduced to a statement about the map.
explainer sections: ['shape', 'tape', 'rule', 'halt', 'related-machines']

external: {"tracker": {"class": "Bell-like"}}
families.json: R15 Collatz-like maps and cryptids (parked) {"m": "1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---", "id": 119197, "st": "open", "tc": "Bell-like", "old": "F04", "set": "T55", "set_size": 3, "folder": "holdouts/1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---", "pr": [], "map": false, "dm": ""}
levgram: pass=False K=3 depth=9 compression=25228.2 family=R15 depths=[0, 37, 57, 3329952, 36, 18, 12, 3, 3, 1]
auto-sweep.tsv: {'log10_steps': '22515.913', 'macro_steps': '6516000', 'schedule': '3b2@0', 'result': 'open', 'prev_deepest_claim_log10': '112352.9'}
collatz-rules.tsv: {'K': '6', 'log10_steps_30s_without': '6391.8', 'log10_steps_30s_with': '6765.9', 'collatz_rules': '2', 'collatz_jumps': '29', 'rules_checked_direct': '1', 'instances_checked': '5', 'mismatches': '0'}
affine-sweep.tsv: {'K': '6', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '1130.90', 'macro': '474000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '1286.32', 'macro_2': '538000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '11774976', 'log10steps': '7.07', 'candidate_proofs': '315', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '6133760', 'log10steps': '7.09', 'candidate_proofs': '167', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '50/50', 'iid': '5/50', 'markov': '0/50', 'lat1': '42/50', 'lat2': '17/50', 'lat3': '46/50', 'lat4': '10/50', 'lat5': '3/50', 'lat6': '19/50', 'raw_signals': 'robust: single and triple flips never halt'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '6332', 'carries': '425', 'longest_carry': '80', 'letters': '444', 'four_grams': '541', 'out_conflicts_r0': '16', 'out_conflicts_r16': '5', 'in_conflicts_r0': '6', 'in_conflicts_r16': '4'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '18575', 'log10_steps_15s': '37.436', 'status_15s': 'overflow'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.704', 'nonzeros': '~ 10^85.1', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '0', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '0', 'sweep_log10_30s': '3839.82', 'w1_log10_5s': '2000.47', 'w1_status': 'open', 'w2_log10_5s': '2103.42', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F04"}
regaccel: {"K": 6, "date": "2026-11-20", "digits": 112353, "lead": "72795", "orient": "mir", "result": "running", "seconds": 3600, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 16}
related same_table: 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---, 1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---
mention FAMILIES.md: …| [`1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---`](1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---/README.md) | open | Bell-like | T55 (3) | F04 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
