# 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

summary: Right of the start the tape is a row of blocks of the word 101011, each about four times the one before, all growing in step; from time to time a new smallest block appears. Only partly analysed; open.
family field: nested blocks growing at rates 1 : 4 : 16 : ...  group: G06
verdict: The question is open. Right of the start the tape is a row of blocks u^n (u = 101011) separated by short markers. Each block is about four times as long as the one before it, and all of them grow linearly in the number of trips of the head, the largest by about 3 words every 25 trips and each smaller one four times slower; from time to time the smallest blocks are rebuilt and a new block appears (four blocks at 3&middot;107 steps, five at 6&middot;107). Lean proves the crossing of a block in state D, in both of its forms. No halt in 3&middot;108 steps; the markers, which act like digits, are not worked out yet.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 7.71&times;1015 steps (exact macro run) | [kernel] Crossing a block | [trusted] Blocks in the ratio 1 : 4 : 16 : ... | [heuristic] A counter in the markers | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The only halting transition is F reading 1.
explainer sections: ['shape', 'blocks', 'halt', 'related-machines']

external: {"tracker": {"class": "Shift-overflow structural counter"}}
levgram: pass=False K=6 depth=31 compression=25.6 family=None depths=[0, 1, 0, 2, 1063, 536, 534, 533, 1, 0, 2, 2, 0, 4, 13, 7, 2, 1, 3, 266, 267, 729, 139, 84, 20, 46, 27, 13, 3, 1, 0, 1]
auto-sweep.tsv: {'log10_steps': '13.019', 'macro_steps': '21960000', 'schedule': '6b2@0,6b2:o@14269000', 'result': 'open', 'prev_deepest_claim_log10': '15.9'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '10.28', 'macro': '1102000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '10.28', 'macro_2': '1098000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '8667136', 'log10steps': '7.12', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '14492672', 'log10steps': '7.58', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '506', 'N': '7681080', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '1/50', 'flip3': '5/50', 'unif': '39/50', 'iid': '36/50', 'markov': '20/50', 'lat1': '33/50', 'lat2': '3/50', 'lat3': '5/50', 'lat4': '6/50', 'lat5': '41/50', 'lat6': '5/50', 'raw_signals': 'gaps: seg 0 (p=1 sea 1): 100% of 154 defect gaps divisible by 2'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '3482', 'carries': '184', 'longest_carry': '34', 'letters': '211', 'four_grams': '345', 'out_conflicts_r0': '25', 'out_conflicts_r16': '0', 'in_conflicts_r0': '11', 'in_conflicts_r16': '2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '115000000', 'log10_steps_15s': '14.319', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '5.366', 'nonzeros': '6_230', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '0', 'out_of_time': '4', 'hung': '2', 'no_seed': '6', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '11.62', 'w1_log10_5s': '10.53', 'w1_status': 'open', 'w2_log10_5s': '10.67', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 6, "date": "2026-11-19", "digits": 16, "lead": "439163", "orient": "mir", "result": "running", "seconds": 1202, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 9}
related same_table: 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA
mention FAMILIES.md: …| [`1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---`](1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---/README.md) | open | Shift-overflow structural counter | T120 (2) | F06 |  |…
mention followup/warm-history-ngram.md: …| 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---, 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA | `RWL_mod` |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
