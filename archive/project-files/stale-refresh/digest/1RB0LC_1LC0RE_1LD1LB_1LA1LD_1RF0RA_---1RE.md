# 1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE

summary: Sweeps alternately complement the period-3 background; at the right end the list (100)^x 1011 [(010)^a 11]* (010)^n 01 has its last block shrinking by 2 per sweep and the inner blocks by multiples of 4, while the front counter x roughly doubles or drops by 5 and feeds new blocks into the list.
family field: Complementing sweeper on a list of (010)^n blocks with a doubling front counter  group: G01
verdict: The question is open. Each sweep of the head turns the period-3 background into its complement (010 &harr; 101, 100 &harr; 011, 001 &harr; 110; six shift rules proved in Lean). Read when the head is at the right end in state B, the tape is (100)^x 1011 (010)^a1 11 (010)^a2 11 &hellip; (010)^n 01: the last block n loses 2 copies per visit, the inner blocks lose 4, 4, 12, 20, &hellip; (one block stays at 100 or 120 for a long time), new blocks appear behind the front counter x, which often doubles or drops by 5 from one visit to the next like a binary counter. When the last block is used up, 120 1101 turns into a new last block of 119. No closed map yet.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/sqrt | [kernel] Complementing shift rules | [trusted] No halt in the first 3&middot;1010 steps | [trusted] No halt in the first 7.58&times;1018 steps (exact macro run) | [trusted] The list at the right-end visits | [trusted] No halt in the first 1.41&times;10116 steps (region-memo accelerator) | [heuristic] Deterministic counter, no sign of a halt | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The block list is understood one visit at a time; the front counter and the birth of new blocks have not been reduced to a map.
explainer sections: ['sweeps', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}}
levgram: pass=True K=3 depth=39 compression=1254.7 family=None depths=[0, 254594, 126769, 291226, 108166, 89595, 31834, 34677, 36408, 13526, 11200, 3998, 4320, 4547, 1689, 1402, 497, 546, 574, 212, 184, 73, 57, 80, 27, 31, 14, 9, 11, 7, 4, 6, 0, 5, 1, 4, 0, 4, 0, 1]
auto-sweep.tsv: {'log10_steps': '12.743', 'macro_steps': '23414000', 'schedule': '3@0,3:a@7980000,3@12174000,3:o@16487000,3@20700000', 'result': 'open', 'prev_deepest_claim_log10': '116.1'}
affine-sweep.tsv: {'K': '6', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '9.92', 'macro': '710000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '9.90', 'macro_2': '696000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14701568', 'log10steps': '7.17', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '15182848', 'log10steps': '7.48', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '3:001', 'right_seg': '3:011', 'real': '0/1', 'flip1': '14/50', 'flip3': '34/50', 'unif': '50/50', 'iid': '48/50', 'markov': '8/50', 'lat1': '49/50', 'lat2': '48/50', 'lat3': '44/50', 'lat4': '39/50', 'lat5': '35/50', 'lat6': '29/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '3', 'macro_15s': '100200000', 'log10_steps_15s': '14.114', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.907', 'nonzeros': '6_533', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '0', 'sweep_log10_30s': '11.40', 'w1_log10_5s': '9.84', 'w1_status': 'open', 'w2_log10_5s': '9.71', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 3, "date": "2026-11-19", "digits": 117, "lead": "141561", "orient": "fwd", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 47}
related same_table: 1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE
mention FAMILIES.md: …| [`1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE`](1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE/README.md) | open | Skelet 1-like Class 1 | T77 (2) | F06 |  |…
mention followup/levgram.md: …| 1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE | - | 3 | 39 | 1255 | 2.0 | G01 |…
mention followup/attractor-lap.md: …## 1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE: technique does not apply as is…
mention followup/return-shape.md: …| `1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE` | 17 halts, 1 nonterminal limit |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
