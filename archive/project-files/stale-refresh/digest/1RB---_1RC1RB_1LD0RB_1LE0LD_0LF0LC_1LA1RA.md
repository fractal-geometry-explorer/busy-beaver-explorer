# 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA

summary: A sweeping head over a 1010… background that it shifts by one cell each pass; a growing crowd of defects (doubled 0s, doubled 1s, 0000) drifts on the slow left side; chaotic, open. Accelerated run: no halt in 5.47e12 steps.
family field: bouncer over a 10 background with a defect gas  group: G10
verdict: The question is open. A sweeping head over a 1010… background that it shifts by one cell each pass; a growing crowd of defects (doubled 0s, doubled 1s, 0000) drifts on the slow left side; chaotic, open. Lean proves no halt in the first 107 steps (the first 10,000 by the kernel alone), 8 shift rules of the sweeps; the rest of the description below is observation of the run, marked as such.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 5.47&middot;1012 steps (accelerated run, blocks of 4) | [heuristic] Growth shape: power/sqrt | [kernel] 8 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer over a 10 background with a defect gas | [kernel] 8 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer over a 10 background with a defect gas | [open] Does it halt from blank tape?
open claim: Not known. The machine halts on A reading 1. The closed tape language with windows of 5 cells (bbtools.ctl) allows that only with 11010 or 11011 to the right of the head; nothing tighter was found.
explainer sections: ['structure', 'halting', 'proved', 'later', 'shape']

external: {"tracker": {"class": "Structural counter + chaotic edge"}}
levgram: pass=False K=4 depth=63 compression=4.4 family=None depths=[0, 133, 133, 406, 361, 110, 13, 14, 6, 19, 12, 13505, 14, 15, 13494, 14, 8, 26966, 13487, 16, 8, 6750, 6742, 9, 8, 14, 6, 855, 7, 178, 1424, 634, 634, 9, 142, 263, 1031, 497, 400, 689, 367, 643, 252, 184, 229, 372, 428, 286, 509, 342, 356, 321, 451, 391, 337, 337, 342, 319, 311, 307, 289, 297, 279, 268]
auto-sweep.tsv: {'log10_steps': '9.177', 'macro_steps': '3582000', 'schedule': '6b3@0,12@2941000,12:o@3446000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.78', 'macro': '678000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.71', 'macro_2': '616000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14542848', 'log10steps': '7.16', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '3051520', 'log10steps': '8.9', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '2:10', 'right_seg': '2:01', 'real': '0/1', 'flip1': '8/50', 'flip3': '19/50', 'unif': '50/50', 'iid': '46/50', 'markov': '0/50', 'lat1': '43/50', 'lat2': '39/50', 'lat3': '31/50', 'lat4': '27/50', 'lat5': '28/50', 'lat6': '35/50', 'raw_signals': 'order: markov never halts but iid does (92%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4', 'macro_15s': '36600000', 'log10_steps_15s': '11.152', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.891', 'nonzeros': '948', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '0', 'sweep_log10_30s': '8.43', 'w1_log10_5s': '7.90', 'w1_status': 'open', 'w2_log10_5s': '7.93', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
mention FAMILIES.md: …| [`1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA`](1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA/README.md) | open | Structural counter + chaotic edge | T12 (4) | F08 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
