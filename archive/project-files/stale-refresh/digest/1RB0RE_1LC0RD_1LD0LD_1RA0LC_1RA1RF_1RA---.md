# 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---

summary: A binary counter whose digits are pairs of 10-blocks, ticked once per sweep by an exact increment rule (checked on 24,787 sweeps, its first cases proved in Lean); rare merge and end events change the digit list.
family field: block list with carries (unclassified)  group: G06
verdict: The question is open. The machine is a binary counter whose digits are pairs of blocks of 10s. One sweep adds one to it, with an exact rule and an exact step count. That rule is checked against the machine on 24,787 sweeps, and its first two cases are proved in Lean for every size. Rare merge and end events change the list of digits, and they are only partly described.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 8.94&times;1017 steps (exact macro run) | [kernel] Shift rules of the sweep | [kernel] The first two cases of the tick | [trusted] One sweep is a binary increment | [trusted] No halt in the first 4.88&times;1039 steps (region-memo accelerator) | [heuristic] A list of blocks with carries | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The block dynamics has not been reduced to a rule.
explainer sections: ['shape', 'blocks', 'counter', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 2"}}
levgram: pass=False K=2 depth=48 compression=55.7 family=None depths=[0, 0, 3904, 5348, 1, 1950, 7, 2681, 974, 9, 11, 1817, 11, 5, 242, 673, 4, 116, 9, 330, 59, 5, 2, 187, 10, 1, 13, 79, 9, 3, 3, 36, 3, 0, 1, 12, 11, 1, 0, 4, 2, 0, 0, 0, 4, 0, 0, 0, 3]
auto-sweep.tsv: {'log10_steps': '12.317', 'macro_steps': '27170000', 'schedule': '2b@0,2b:s@10372000,2b:as@14836000,2b@20013000,2b:a@24718000', 'result': 'open', 'prev_deepest_claim_log10': '39.7'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '9.60', 'macro': '1296000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '9.65', 'macro_2': '1358000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '12726272', 'log10steps': '7.1', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '6026240', 'log10steps': '10.64', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '1:0', 'right_seg': '1:0', 'real': '0/1', 'flip1': '27/50', 'flip3': '43/50', 'unif': '50/50', 'iid': '49/50', 'markov': '7/50', 'lat1': '43/50', 'lat2': '24/50', 'lat3': '10/50', 'lat4': '11/50', 'lat5': '10/50', 'lat6': '7/50', 'raw_signals': 'gaps: seg 1 (p=1 sea 0): 97% of 234 defect gaps divisible by 2'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '5184', 'carries': '13', 'longest_carry': '4', 'letters': '18', 'four_grams': '78', 'out_conflicts_r0': '0', 'out_conflicts_r16': '0', 'in_conflicts_r0': '4', 'in_conflicts_r16': '1'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '153000000', 'log10_steps_15s': '13.792', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.196', 'nonzeros': '3_375', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '10.63', 'w1_log10_5s': '9.85', 'w1_status': 'open', 'w2_log10_5s': '9.63', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 6, "date": "2026-11-19", "digits": 40, "lead": "488186", "orient": "fwd", "result": "running", "seconds": 1201, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 14}
related same_table: 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---
mention FAMILIES.md: …| [`1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---`](1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---/README.md) | open | Skelet 1-like Class 2 | T80 (2) | F06 |  |…
mention DEEPMIND_NEIGHBOURS.md: …### 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- and 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---…
mention followup/frontier-window.md: …1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA, 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---,…
mention followup/write-only-test.md: …| 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- | leftward | 12 | 0.000 | 0.0000 (110) | block list with carries (unclassified) |…
mention followup/contract-sat.md: …| 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- | left | none with up to 11 classes | none, same settings |…
mention followup/token-grammar.md: …| 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- | 144 | 142 | 2 |…
mention LEADS-50(5 Dec): …| 42 | 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- and 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- (tracker: Skelet 1-like Class 2) | Adapt busycoq's Sk1Class2_v4 TM12 method (composition of one-call segments; one boolean computation replacing checkpoints, a halting proof) rather than Sk1Class2_v2, which failed on a rule. | The class has a merged halting proo…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
