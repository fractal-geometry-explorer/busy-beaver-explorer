# 1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---

summary: A bouncer: the head sweeps between a counter at the left and the right end, turning an 8-cell word P into Q and back. The counter is a row of groups 11 P^a s P^b s' P^c whose separators cycle through four 6-cell digits; how far left each sweep reaches is set by the counter, and a run of Q at the right is eaten a few words per trip until a new group is built. Accelerated run: no halt in 2.45e13 steps.
family field: bouncer over a counter of grouped runs  group: G05
verdict: The question is open. Lean proves no halt in the first 107 steps and proves the sweeps and the turn at the right end for every length (lean/Sweep.lean). The plain C simulator finds no halt in the first 1011 steps. The counter at the left, which decides where each sweep turns back, is described only from observation.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] The sweeps and the turn at the right end | [trusted] No halt in the first 1011 steps | [trusted] No halt in the first 2.45&middot;1013 steps (accelerated run, best mode) | [heuristic] A counter of groups at the left | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The machine halts only when state F reads a 1. The sweeps and turns proved in Lean never do; a halt could only come from the work at the left turn, on the counter, whose exact rule has not been found.
explainer sections: ['shape', 'words', 'sweep', 'counter', 'halt', 'proved', 'related-machines']

external: {"tracker": {"class": "Shift-overflow structural counter"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RAHHH.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RAHHH.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=False K=8 depth=57 compression=13.6 family=None depths=[0, 0, 1, 1, 886, 888, 252, 272, 915, 220, 199, 379, 66, 63, 72, 16, 40, 13, 17, 6, 24, 5, 5, 9, 3, 4, 4, 5, 3, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '13.39', 'macro_steps': '20987000', 'schedule': '8b@0,8b:a@10446000', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.35', 'macro': '1554000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.34', 'macro_2': '1520000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '11353088', 'log10steps': '7.06', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '8b', 'sample': 'edge', 'macro': '3553280', 'log10steps': '11.82', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '8:10010100', 'real': '0/1', 'flip1': '11/50', 'flip3': '17/50', 'unif': '50/50', 'iid': '18/50', 'markov': '12/50', 'lat1': '13/50', 'lat2': '0/50', 'lat3': '1/50', 'lat4': '0/50', 'lat5': '13/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2 never halt (lat1 26%); gaps: seg 0 (p=1 sea 1): 100% of 85 defect gaps divisible by 2'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '2697', 'carries': '144', 'longest_carry': '18', 'letters': '152', 'four_grams': '241', 'out_conflicts_r0': '9', 'out_conflicts_r16': '0', 'in_conflicts_r0': '16', 'in_conflicts_r16': '2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '184000000', 'log10_steps_15s': '9.419', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.33', 'nonzeros': '7_635', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '9', 'out_of_time': '3', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.92', 'w1_log10_5s': '7.45', 'w1_status': 'open', 'w2_log10_5s': '7.47', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---
related same_run: 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC
mention FAMILIES.md: …| [`1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---`](1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---/README.md) | open | Shift-overflow structural counter | T86 (2) | F01 |  |…
mention followup/fuzzscreen.md: …| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | 1:1 / 8:10010100 | mod 2 | 0/200 | 22% | 32% |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
