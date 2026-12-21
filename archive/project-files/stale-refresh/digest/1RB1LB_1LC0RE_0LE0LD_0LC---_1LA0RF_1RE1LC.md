# 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC

summary: Segments of the word 1110 with markers between them; a 00 marker walks through a segment, moving words from one side to the other, and restarts at the far left when done, while a counter right of the start gains a cell each time the run is 1.5 times older; macro rule not proved. Accelerated run: no halt in 8.41e22 steps.
family field: segment cascade with a walking marker + counter (unresolved)  group: G02
verdict: The question is open. The left side is a list of segments xn (x = 1110) separated by 1 0 11 0 and 00 markers. Lean proves the twelve shift rules the sweeps use; the cascade is only observed.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 8.41&middot;1022 steps (accelerated run, blocks of 4 and a back symbol) | [heuristic] Growth shape: exp/sqrt | [kernel] Shift rules | [heuristic] The walking marker | [heuristic] The counter on the right | [trusted] Size of the tape description (family screen) | [heuristic] Proposed family: F01, periodic blocks driven by a bounded engine | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Open: the rule of the cascade is not proved and the halting transition (D reading 1) is not located in it.
explainer sections: ['screen', 'shape', 'tape', 'halt', 'related-machines']

external: {"tracker": {"class": "Unknown"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB1LB_1LC0RE_0LE0LD_0LCHHH_1LA0RF_1RE1LC.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RB1LB_1LC0RE_0LE0LD_0LCHHH_1LA0RF_1RE1LC.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=True K=4 depth=11 compression=38.3 family=None depths=[0, 615, 886, 1922, 2074, 1041, 811, 199, 20, 14, 0, 3]
auto-sweep.tsv: {'log10_steps': '16.583', 'macro_steps': '9319000', 'schedule': '4b@0', 'result': 'open', 'prev_accel_log10': '22.925', 'prev_deepest_claim_log10': '22.9'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '15.15', 'macro': '316000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '15.15', 'macro_2': '304000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '788480', 'log10steps': '6.02', 'candidate_proofs': '15', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '4b', 'sample': 'edge', 'macro': '2246656', 'log10steps': '15.95', 'candidate_proofs': '273', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '4:0001', 'right_seg': '1:1', 'real': '0/1', 'flip1': '1/50', 'flip3': '2/50', 'unif': '50/50', 'iid': '49/50', 'markov': '45/50', 'lat1': '43/50', 'lat2': '33/50', 'lat3': '39/50', 'lat4': '22/50', 'lat5': '22/50', 'lat6': '10/50', 'raw_signals': 'gaps: seg 1 (p=1 sea 1): 97% of 102 defect gaps divisible by 2'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '5431', 'carries': '161', 'longest_carry': '44', 'letters': '171', 'four_grams': '305', 'out_conflicts_r0': '26', 'out_conflicts_r16': '5', 'in_conflicts_r0': '29', 'in_conflicts_r16': '11'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '109200000', 'log10_steps_15s': '16.878', 'status_15s': 'open', 'K_240s': '4b', 'macro_240s': '2220400000', 'log10_steps_240s': '22.926', 'status_240s': 'open'}
iqs-sweep.tsv: {'status': 'OVER_LOOPS', 'loops': '49939', 'sec': '3.896', 'nonzeros': '3_152', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '11', 'out_of_time': '1', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '15.70', 'w1_log10_5s': '15.34', 'w1_status': 'open', 'w2_log10_5s': '15.15', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F09"}
related same_table: 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---
mention FAMILIES.md: …| [`1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC`](1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC/README.md) | open | Unknown | T74 (2) | F09 |  |…
mention followup/levgram.md: …| 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC | - | 4 | 11 | 38 | 1.5 | G02 |…
mention followup/iterated-quick-sim.md: …| `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` | 10^15.22 (rleaccel.cpp, K 4) | 10^22.93 (K 4, back) |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
