# 1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---

summary: Two long blocks of ones left of the start trade cells, 8 three-cell words in for every 6 out per cycle, so each regime is about 4/3 as long as the last: a Collatz-like 4n/3 map with a short tail of small blocks; halting not reduced yet.
family field: Collatz-like 4n/3 map + prefix  group: G02
verdict: The question is open. The left side is two big blocks of ones (at 109 steps B&gt;0 1^37710 0 1^7702 0 1^138); every cycle moves 18 cells out of one and 24 into the other, so the regimes grow by 4/3. Lean proves the 40 cycle rules used on the run to 1015 steps; the accelerated run reaches 1040 steps without a halt. Its regime lengths follow the same pattern as those of 1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/sqrt | [kernel] The cycle rules | [trusted] No halt up to 1040 steps | [trusted] No halt in the first 8.24&times;10113165 steps (region-memo accelerator) | [heuristic] The 4/3 map | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Open: the end-of-regime rule is not extracted, so the halting transition (F reading 1) is not reduced to a condition on the map.
explainer sections: ['shape', 'tape', 'rule', 'halt', 'related-machines']

external: {"tracker": {"class": "Bell-like"}}
families.json: R15 Collatz-like maps and cryptids (parked) {"m": "1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---", "id": 76238, "st": "open", "tc": "Bell-like", "old": "F04", "set": "T55", "set_size": 3, "folder": "holdouts/1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---", "pr": [], "map": false, "dm": ""}
levgram: pass=False K=3 depth=8 compression=25613.0 family=R15 depths=[0, 37, 54, 3329528, 34, 19, 7, 7, 1]
auto-sweep.tsv: {'log10_steps': '20302.702', 'macro_steps': '5890000', 'schedule': '3b2@0', 'result': 'open', 'prev_deepest_claim_log10': '113165.9'}
affine-sweep.tsv: {'K': '3b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '1900.48', 'macro': '548000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '1971.19', 'macro_2': '568000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '10431488', 'log10steps': '7.02', 'candidate_proofs': '315', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '6788096', 'log10steps': '7.13', 'candidate_proofs': '366', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '3:010', 'right_seg': '1:1', 'real': '0/1', 'flip1': '0/50', 'flip3': '1/50', 'unif': '47/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '42/50', 'lat2': '20/50', 'lat3': '38/50', 'lat4': '6/50', 'lat5': '4/50', 'lat6': '19/50', 'raw_signals': 'blocklang: iid and markov block resamples never halt (unif 94%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '22024', 'log10_steps_15s': '37.389', 'status_15s': 'overflow'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.77', 'nonzeros': '~ 10^78.7', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '0', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '3', 'sweep_back': '1', 'sweep_log10_30s': '7141.66', 'w1_log10_5s': '2197.58', 'w1_status': 'open', 'w2_log10_5s': '2205.83', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F04"}
regaccel: {"K": 6, "date": "2026-11-20", "digits": 113166, "lead": "82481", "orient": "fwd", "result": "running", "seconds": 3600, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 15}
related same_table: 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---, 1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---
mention FAMILIES.md: …| [`1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---`](1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---/README.md) | open | Bell-like | T55 (3) | F04 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
