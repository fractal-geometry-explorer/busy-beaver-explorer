# 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF

summary: A counter whose digits are blocks of 1s: each cycle starts a carry wave that halves the digits it passes while they are odd; proved in Lean that it halts iff a wave reaches the left end carrying 2^t - 1 (halts_iff); no halt for 9&middot;10<sup>52</sup> steps; open (Collatz-like).
family field: counter with a halving carry wave (Collatz-like)  group: G07
verdict: The question is open, but reduced to arithmetic. Lean proves (kernel) that the machine halts from blank tape exactly when an explicit map on lists of numbers reaches none: when a carry wave arrives at the left end of the tape with the value 1, i.e. when the value carried onto the leftmost digit is of the form 2t&minus;1. Iterating the map exactly shows no halt for the first 9&middot;1052 steps; heuristically the chance of a halt is negligible.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: fixed/sqrt | [kernel] Shift rules | [trusted] No halt in the first 1011 steps | [kernel] Halting is equivalent to an arithmetic iteration | [trusted] No halt in the first 9&middot;1052 steps | [heuristic] Almost surely it never halts | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Open: equivalent (Lean) to whether the digit iteration ever delivers 2t&minus;1 to the left end, a Collatz-like question about the binary digits of the carried values.
explainer sections: ['counter', 'wave', 'proof', 'question', 'twin', 'shape', 'related-machines']

external: {"tracker": {"class": "Cubic Mess"}, "deepmind": {"kind": "reduction", "path": "Accelerations/M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF.lean", "how": "Stacked"}, "dm_stack": {"pr": 58, "commit": "fdfcc90", "date": "3 December 2026", "path": "Accelerations/StackReduction/M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "4 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "7089d03",
levgram: pass=False K=2 depth=44 compression=459.4 family=None depths=[0, 1, 1, 43635, 43634, 0, 4, 3, 21817, 0, 16360, 2, 2728, 0, 1364, 0, 345, 0, 425, 0, 298, 0, 147, 0, 69, 0, 37, 1, 23, 0, 7, 0, 6, 0, 4, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '11.702', 'macro_steps': '4732000', 'schedule': '8b3@0,6b3@1702000,6b3:s@2655000,6b3:os@3675000,6b3:o@4594000', 'result': 'open', 'prev_deepest_claim_log10': '53.0'}
affine-sweep.tsv: {'K': '6', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '9.15', 'macro': '728000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '9.16', 'macro_2': '788000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '270336', 'log10steps': '8.1', 'candidate_proofs': '20', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '5170176', 'log10steps': '10.6', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '504', 'N': '7620480', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '0/50', 'flip3': '1/50', 'unif': '10/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '7/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,3,5 never halt (lat1 14%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '1b', 'macro_15s': '100200000', 'log10_steps_15s': '13.839', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.414', 'nonzeros': '9_604', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '0', 'sweep_log10_30s': '10.15', 'w1_log10_5s': '9.65', 'w1_status': 'open', 'w2_log10_5s': '10.16', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
related same_tapes: 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF
mention FAMILIES.md: …| [`1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`](1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/README.md) | open | Cubic Mess | - | F10 | DeepMind: reduction |…
mention followup/levgram.md: …1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF, whose reduction is proved in Lean. The map agrees with all 2,583 cycles…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
