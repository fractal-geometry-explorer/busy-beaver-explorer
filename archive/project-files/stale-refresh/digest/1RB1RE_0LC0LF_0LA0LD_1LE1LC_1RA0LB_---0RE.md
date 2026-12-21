# 1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE

summary: A rewriting system on the left end of a word of blocks a^n, x^n (a = 10, x = 1000) with a slow counter y^K at the right; each sweep turns one x into three a. Basic rules proved in Lean; the nested map not yet found.
family field:   group: left-end block rewriting (x → 3a), nested
verdict: The question is open. The machine rewrites the left end of a word of blocks an and xn: each sweep of the head turns one x into three a (proved in Lean for all block lengths, with or without a stack of a's to the left). The rules for the deeper levels of the word are only observed, so no map is known yet. No halt in 109 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.96·10281 steps (accelerated run) | [heuristic] Growth shape: exp/sqrt | [kernel] The basic sweeps | [trusted] The next level, observed | [kernel] Where it would halt | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The basic sweeps are proved, but the rules for the deeper levels of the word, and so a map on the block lengths, are not found yet (see "For later" in the README).
explainer sections: ['tape', 'halt', 'shape', 'related-machines']

external: {"tracker": {"class": "Quadratic Mess"}}
levgram: pass=False K=8 depth=63 compression=632.4 family=None depths=[0, 57, 11476, 317638, 18, 10, 13, 8, 2, 2, 1, 3, 1, 3, 2, 1, 1, 1, 1, 3, 3, 0, 5, 1, 3, 2, 1, 2, 1, 2, 3, 1, 1, 4, 0, 4, 5, 1, 3, 1, 2, 3, 4, 6, 3, 4, 3, 4, 1, 2, 1, 1, 0, 2, 4, 0, 3, 2, 2, 2, 5, 1, 1, 3]
auto-sweep.tsv: {'log10_steps': '90.393', 'macro_steps': '22743000', 'schedule': '4b@0,4b:a@8690000,4b@16341000', 'result': 'open', 'prev_deepest_claim_log10': '281.3'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '12.76', 'macro': '1046000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '12.76', 'macro_2': '922000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '12370944', 'log10steps': '7.09', 'candidate_proofs': '1', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '14844928', 'log10steps': '10.77', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '2:10', 'right_seg': '1:0', 'real': '0/1', 'flip1': '1/50', 'flip3': '0/50', 'unif': '50/50', 'iid': '48/50', 'markov': '34/50', 'lat1': '50/50', 'lat2': '50/50', 'lat3': '47/50', 'lat4': '50/50', 'lat5': '42/50', 'lat6': '40/50'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '4222', 'carries': '2254', 'longest_carry': '492', 'letters': '2266', 'four_grams': '2519', 'out_conflicts_r0': '66', 'out_conflicts_r16': '10', 'in_conflicts_r0': '64', 'in_conflicts_r16': '5'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4', 'macro_15s': '2307919', 'log10_steps_15s': '37.625', 'status_15s': 'overflow'}
iqs-sweep.tsv: {'status': 'OVER_LOOPS', 'loops': '49985', 'sec': '4.558', 'nonzeros': '132_177', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '7', 'out_of_time': '3', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '16.18', 'w1_log10_5s': '12.77', 'w1_status': 'open', 'w2_log10_5s': '12.76', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
related same_table: 1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA
mention FAMILIES.md: …| [`1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE`](1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/README.md) | open | Quadratic Mess | T81 (2) | F10 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
