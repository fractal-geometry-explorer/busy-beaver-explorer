# 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC

summary: A counter on a periodic background: between rare rebuilds the right part of the tape is a row of four-valued digits separated by runs of the word 01011111, and every pass steps the lowest digit and sends a carry on two of its four steps, so each digit moves half as often as the one to its right. Accelerated run: no halt in 2.85e13 steps.
family field:   group: counter on a periodic background
verdict: Open. Between rare rebuilds the machine is a binary counter written with four-valued digits on a background of the word 01011111; this is checked against the simulator over 108 steps. The rebuilds (ten so far, the last at step 29,787,121; none up to 2·1010) are not understood, so there is no decision.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 2.85&middot;1013 steps (accelerated run, best mode) | [trusted] The counter passes | [trusted] Ten rebuilds, no halt in 2·10^10 steps | [heuristic] Nonhalting expected | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The self-similar structure is described here, but its rules were not derived or proved; this machine was left at a first analysis.
explainer sections: ['counter', 'shape', 'related-machines']

external: {"tracker": {"class": "Shift-overflow structural counter"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RBHHH_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RBHHH_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=False K=8 depth=57 compression=13.6 family=None depths=[0, 0, 1, 1, 886, 888, 252, 272, 915, 220, 199, 379, 66, 63, 72, 16, 40, 13, 17, 6, 24, 5, 5, 9, 3, 4, 4, 5, 3, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '13.455', 'macro_steps': '22595000', 'schedule': '8b@0', 'result': 'open', 'prev_deepest_claim_log10': '7.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.30', 'macro': '1414000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.30', 'macro_2': '1394000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '11378688', 'log10steps': '7.06', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '8b', 'sample': 'edge', 'macro': '3856384', 'log10steps': '11.9', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '8:10010100', 'real': '0/1', 'flip1': '12/50', 'flip3': '16/50', 'unif': '50/50', 'iid': '22/50', 'markov': '22/50', 'lat1': '15/50', 'lat2': '0/50', 'lat3': '1/50', 'lat4': '0/50', 'lat5': '22/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2 never halt (lat1 30%); gaps: seg 0 (p=1 sea 1): 100% of 85 defect gaps divisible by 2'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '2697', 'carries': '154', 'longest_carry': '18', 'letters': '163', 'four_grams': '257', 'out_conflicts_r0': '15', 'out_conflicts_r16': '0', 'in_conflicts_r0': '17', 'in_conflicts_r16': '2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '163000000', 'log10_steps_15s': '9.366', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.448', 'nonzeros': '7_635', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '9', 'out_of_time': '3', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.89', 'w1_log10_5s': '7.45', 'w1_status': 'open', 'w2_log10_5s': '7.46', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA
related same_run: 1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---
mention FAMILIES.md: …| [`1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC`](1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC/README.md) | open | Shift-overflow structural counter | T59 (2) | F01 |  |…
mention followup/fuzzscreen.md: …| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | 1:1 / 8:10010100 | mod 2 | 0/200 | 28% | 42% |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
