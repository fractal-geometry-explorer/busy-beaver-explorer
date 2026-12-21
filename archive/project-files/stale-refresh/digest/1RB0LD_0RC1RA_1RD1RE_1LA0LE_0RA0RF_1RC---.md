# 1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---

summary: The tape is a stack of levels 1^n (01)^m. The head works on level 1: each trip turns three ones into five copies of 01, and when fewer than three ones are left the level is rebuilt about 10/3 times larger, either taking a 01 from level 2, or making level 2 take one trip of its own (a carry). Which happens is set by the size of level 1 modulo 3.
family field: multi-level counter (a stack of 1^n (01)^m levels)  group: G05
verdict: The question is open. Lean proves the trip rule and the seven rules that end an epoch in the common cases, for every size (lean/Rules.lean). Followed with these rules, the run from blank tape has not halted in 1039,417 steps: 37,692 epochs, all but one of which are instances of the proved rules. Whether it ever halts depends on the residues modulo 3 of numbers that grow by about 10/3 per epoch, a Collatz-like question.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [kernel] The trip and the start | [kernel] The epoch ends, in the common cases | [trusted] No halt in the first 1039,417 steps | [trusted] No halt in the first 6.45&times;10322058 steps (region-memo accelerator) | [heuristic] The rule at every level | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The machine halts only when state F reads a 1; no proved rule does that, and plain simulation of all 8,064 event configurations with up to two small extra levels found no halt. A proof of non-halting would need rules for every case (the carries and small levels too) closing over all stacks that can arise; the order in which the cases come is set by sizes modulo 3.
explainer sections: ['shape', 'stack', 'trip', 'events', 'recursion', 'halt', 'proved', 'related-machines']

external: {"tracker": {"class": "Bell-like"}}
levgram: pass=False K=2 depth=3 compression=373.6 family=None depths=[0, 4673, 4662, 4]
auto-sweep.tsv: {'log10_steps': '75410.631', 'macro_steps': '1734000', 'schedule': '2b@0', 'result': 'open', 'prev_deepest_claim_log10': '322058.8'}
collatz-rules.tsv: {'K': '6b', 'log10_steps_30s_without': '42215.2', 'log10_steps_30s_with': '40013.8', 'collatz_rules': '0', 'collatz_jumps': '0', 'rules_checked_direct': '0', 'instances_checked': '0', 'mismatches': '0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '12731.06', 'macro': '492000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '12476.95', 'macro_2': '482000', 'status_2': '-'}
order-splits.tsv: {'K': '2', 'back': '1', 'log10_steps_without': '53012.60', 'log10_steps_with_order_splits': '53557.44'}
drain-jumps.tsv: {'K': '2', 'back': '1', 'log10_steps_g_30s': '49289.7', 'log10_steps_j_30s': '47650.0', 'drain_jumps': '0', 'cycles_in_them': '0'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '9871360', 'log10steps': '6.99', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '1299456', 'log10steps': '42519.47', 'candidate_proofs': '87', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '503', 'N': '7590270', 'left_seg': '1:1', 'right_seg': '2:01', 'real': '0/1', 'flip1': '0/50', 'flip3': '1/50', 'unif': '40/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '0/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'blocklang: iid and markov block resamples never halt (unif 80%); gaps: seg 0 (p=1 sea 1): 100% of 96 defect gaps divisible by 2'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '4753', 'carries': '29', 'longest_carry': '8', 'letters': '33', 'four_grams': '63', 'out_conflicts_r0': '1', 'out_conflicts_r16': '0', 'in_conflicts_r0': '3', 'in_conflicts_r16': '0'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '2783', 'log10_steps_15s': '36.615', 'status_15s': 'overflow'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.036', 'nonzeros': '~ 10^935.0', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '0', 'out_of_time': '12', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '28243.83', 'w1_log10_5s': '14314.34', 'w1_status': 'open', 'w2_log10_5s': '14834.08', 'w2_status': 'open'}
drain-jumps-runlengths.tsv: {'K': '2', 'back': '1', 'macro': '808000', 'log10_steps': '49289.7', 'order_jumps': '409', 'back_to_back_runs': '395', 'mean_run': '1.04', 'max_run': '2', 'share_of_macro_in_order_jumps': '0.001', 'share_in_runs_ge4': '0.000', 'runs_of_doubling_rules': '395'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"L": {"side": "L", "q": "A", "M": "", "E": "0", "D1": "01", "q2": "B", "M2": "", "F": "1", "D0": "11", "cnt": 5161, "nmax": 200}}, "family": "F01"}
regaccel: {"K": 4, "date": "2026-11-20", "digits": 322059, "lead": "64584", "orient": "mir", "result": "running", "seconds": 3600, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 4}
related same_table: 1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD, 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---, 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---
mention FAMILIES.md: …| [`1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---`](1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---/README.md) | open | Bell-like | T13 (4) | F01 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
