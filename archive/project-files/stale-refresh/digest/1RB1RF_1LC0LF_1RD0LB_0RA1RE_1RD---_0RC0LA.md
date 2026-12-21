# 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA

summary: The tape is two periodic regions (00100101 and 11111010) with a few dozen defects; rightward sweeps convert one into the other a word at a time (proved in Lean), the region sizes oscillate, the tape grows like sqrt(steps). Halts only if D reads 1 1. No halt in 10^11 steps. Accelerated run: no halt in 2.17e13 steps.
family field:   group: two periodic regions converting into each other
verdict: The question is open. The tape consists of two periodic regions with a few dozen defects; the head converts one region into the other a word at a time (proved in Lean), and the sizes of the regions go up and down as the tape grows. The machine can only stop when the head in state D reads two 1s, which the sweeps never do. The C simulator runs 1011 steps without a halt; the dynamics of the defects has not been worked out.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/sqrt | [kernel] The sweeps | [kernel] When it halts | [trusted] No halt in 1011 steps | [trusted] No halt in the first 2.17&middot;1013 steps (accelerated run, best mode) | [heuristic] Two regions and a few defects | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. Whether the motion of the defects is regular (a counter) or chaotic, and whether it can ever put 1 1 under the head in state D, has not been worked out.
explainer sections: ['shape', 'regions', 'halting', 'related-machines']

external: {"tracker": {"class": "Shift-overflow structural counter"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RDHHH_0RC0LA.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RDHHH_0RC0LA.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=False K=8 depth=38 compression=11.9 family=None depths=[0, 1, 1, 2040, 37, 21, 482, 499, 471, 78, 14, 202, 96, 7, 36, 66, 31, 10, 10, 34, 7, 4, 10, 7, 4, 5, 3, 3, 3, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1]
auto-sweep.tsv: {'log10_steps': '13.337', 'macro_steps': '22063000', 'schedule': '8b@0', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.31', 'macro': '1448000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.33', 'macro_2': '1498000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '13247488', 'log10steps': '7.12', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '8b', 'sample': 'edge', 'macro': '3262464', 'log10steps': '11.58', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '7/50', 'flip3': '13/50', 'unif': '42/50', 'iid': '30/50', 'markov': '32/50', 'lat1': '32/50', 'lat2': '10/50', 'lat3': '12/50', 'lat4': '6/50', 'lat5': '22/50', 'lat6': '2/50', 'raw_signals': 'gaps: seg 0 (p=1 sea 1): 100% of 106 defect gaps divisible by 2'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '2736', 'carries': '472', 'longest_carry': '126', 'letters': '480', 'four_grams': '593', 'out_conflicts_r0': '20', 'out_conflicts_r16': '3', 'in_conflicts_r0': '22', 'in_conflicts_r16': '3'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '167800000', 'log10_steps_15s': '9.379', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.416', 'nonzeros': '12_668', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '7', 'out_of_time': '5', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.89', 'w1_log10_5s': '7.44', 'w1_status': 'open', 'w2_log10_5s': '7.44', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC
related same_tapes: 1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---
mention FAMILIES.md: …| [`1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA`](1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/README.md) | open | Shift-overflow structural counter | T59 (2) | F01 |  |…
mention followup/return-shape.md: …`1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` was only run in the sweep below (no closure).…
mention LEADS-50(5 Dec): …| 36 | 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA and 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB | Two periodic regions converting into each other (conversion proved in Lean) with a few defects: enumerate defect interactions and search a closed defect set, as for the defect sea. | The bulk is already proved; only a handful of defects carry the open part. | …
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
