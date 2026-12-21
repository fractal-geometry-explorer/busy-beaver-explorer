# 1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB

summary: The tape is a few long solid blocks separated by single 0s; at the left end the first block is cut in the ratio 3 : 1 again and again, and at the right end the blocks are merged back into two. Accelerated run: no halt in 3.03e21 steps.
family field: solid blocks cut in the ratio 3 : 1  group: G13
verdict: The question is open. Lean proves no halt in the first 10,000 steps by the kernel alone and in the first 107 with native_decide; the C simulator finds no halt in the first 109 steps; an exact macro simulator (blocks of 12 cells) finds no halt in the first 1012 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: power/power | [trusted] No halt in the first 1012 steps | [trusted] No halt in the first 3.03&middot;1021 steps (accelerated run, blocks of 2 and a back symbol) | [heuristic] Cutting in the ratio 3 : 1 | [trusted] The halting state, seen from the run | [open] Does it halt from blank tape?
open claim: Not known.
explainer sections: ['structure', 'halting', 'shape']

external: {"tracker": {"class": "Cubic Mess"}, "deepmind": {"kind": "reduction", "path": "Accelerations/M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB.lean", "how": "Stacked"}, "dm_stack": {"pr": 58, "commit": "fdfcc90", "date": "3 December 2026", "path": "Accelerations/StackReduction/M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "4 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "7089d03",
levgram: pass=False K=1 depth=7 compression=2.5 family=None depths=[0, 0, 122, 103, 278, 44, 100, 46]
auto-sweep.tsv: {'log10_steps': '16.595', 'macro_steps': '11242000', 'schedule': '1b2@0,1b2:a@10787000', 'result': 'open', 'prev_deepest_claim_log10': '14.0'}
affine-sweep.tsv: {'K': '3b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '12.16', 'macro': '790000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '11.95', 'macro_2': '680000', 'status_2': '-'}
order-splits.tsv: {'K': '1', 'back': '2', 'log10_steps_without': '15.71', 'log10_steps_with_order_splits': '16.36'}
drain-jumps.tsv: {'K': '1', 'back': '2', 'log10_steps_g_30s': '16.2', 'log10_steps_j_30s': '16.2', 'drain_jumps': '0', 'cycles_in_them': '0'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '1369088', 'log10steps': '7.16', 'candidate_proofs': '1730', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '1b2', 'sample': 'edge', 'macro': '5223424', 'log10steps': '15.6', 'candidate_proofs': '101', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '1/50', 'flip3': '1/50', 'unif': '45/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '-', 'lat2': '-', 'lat3': '-', 'lat4': '-', 'lat5': '-', 'lat6': '-', 'raw_signals': 'blocklang: iid and markov block resamples never halt (unif 90%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '73800000', 'log10_steps_15s': '18.595', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.345', 'nonzeros': '3_260', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '3', 'sweep_back': '1', 'sweep_log10_30s': '13.84', 'w1_log10_5s': '12.70', 'w1_status': 'open', 'w2_log10_5s': '12.55', 'w2_status': 'open'}
drain-jumps-runlengths.tsv: {'K': '1', 'back': '2', 'macro': '7766000', 'log10_steps': '16.2', 'order_jumps': '59754', 'back_to_back_runs': '47851', 'mean_run': '1.25', 'max_run': '7', 'share_of_macro_in_order_jumps': '0.008', 'share_in_runs_ge4': '0.018', 'runs_of_doubling_rules': '47851'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
mention FAMILIES.md: …| [`1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB`](1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB/README.md) | open | Cubic Mess | - | F10 | DeepMind: reduction |…
mention LEADS-50(5 Dec): …| 20 | 1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC, 1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE, 1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB | Port F10's Lean list map (holdouts/F10-doubling: halts iff the map on block lists from [3, 1] gets stuck) to these block-halving (and, for the third, 3:1-cutting) machines, and run the equivalence screen among them. | Their summaries ("the last block is halved over and over, each half moving into the bloc…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
