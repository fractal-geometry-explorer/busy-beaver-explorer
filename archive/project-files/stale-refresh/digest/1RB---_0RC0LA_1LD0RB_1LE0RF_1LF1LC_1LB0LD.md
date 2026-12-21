# 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD

summary: A bouncer: the block at the left end grows by one word every two sweeps, and a chaotic, never-repeating wall in the middle eats the previous block (m = 1461 down to 1455 in 2·10^10 steps). Accelerated run: no halt in 3.85e16 steps.
family field:   group: bouncer with a chaotic wall
verdict: The question is open. The head bounces between the left end, where a block grows by one 6-cell word every two sweeps, and a chaotic wall in the middle that very slowly eats an older block; the wall never repeats and its long-term behaviour is unknown.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: fixed/sqrt | [trusted] A bouncer with a slowly eating wall | [trusted] No halt in the first 6.01&times;1015 steps (region-memo accelerator) | [trusted] No halt in the first 3.85&middot;1016 steps (accelerated run, blocks of 6 and a back symbol) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The decider pipeline of bbchallenge left it open; no proof either way is recorded here yet.
explainer sections: ['wall', 'shape', 'related-machines']

external: {"tracker": {"class": "Shift-overflow bouncer counter"}}
levgram: pass=False K=6 depth=10 compression=65.3 family=None depths=[0, 2, 2712, 3392, 1621, 168, 2, 3, 2, 0, 1]
auto-sweep.tsv: {'log10_steps': '14.305', 'macro_steps': '35123000', 'schedule': '6b2@0', 'result': 'open', 'prev_deepest_claim_log10': '15.8'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '11.45', 'macro': '1334000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '11.42', 'macro_2': '1284000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '852992', 'log10steps': '5.93', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '12279808', 'log10steps': '7.45', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '6:010100', 'right_seg': '1:1', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '50/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '0/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'blocklang: iid and markov block resamples never halt (unif 100%); robust: single and triple flips never halt; gaps: seg 1 (p=1 sea 1): 100% of 20 defect gaps divisible by 3'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '2248', 'carries': '75', 'longest_carry': '46', 'letters': '83', 'four_grams': '116', 'out_conflicts_r0': '3', 'out_conflicts_r16': '0', 'in_conflicts_r0': '1', 'in_conflicts_r16': '0'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '158600000', 'log10_steps_15s': '15.627', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.681', 'nonzeros': '16_155', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '12.89', 'w1_log10_5s': '11.84', 'w1_status': 'open', 'w2_log10_5s': '12.01', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
regaccel: {"K": 6, "date": "2026-11-21", "digits": 16, "lead": "601895", "orient": "mir", "result": "running", "seconds": 3600, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 3000}
related same_table: 1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---, 1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---
mention FAMILIES.md: …| [`1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD`](1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD/README.md) | open | Shift-overflow bouncer counter | T24 (3) | F08 |  |…
mention followup/lap-carry-transducers.md: …1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD (left, k=6) and 1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD--- (right, k=6)…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
