# 1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC

summary: The tape is a chain of long solid blocks separated by single 0s; the last block is halved over and over, each half moving into the block before it, and the chain is rebuilt, sometimes as a ladder of doubling lengths. Accelerated run: no halt in 6.56e20 steps.
family field: chain of solid blocks, the last one halved again and again  group: G13
verdict: The question is open. Lean proves no halt in the first 10,000 steps by the kernel alone and in the first 107 with native_decide; the C simulator finds no halt in the first 109 steps; an exact macro simulator (blocks of 16 cells) finds no halt in the first 1012 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: power/power | [trusted] No halt in the first 1012 steps | [trusted] No halt in the first 6.56&middot;1020 steps (accelerated run, blocks of 1 and a back symbol) | [heuristic] A chain of blocks, the last one halved | [trusted] The halting state, seen from the run | [open] Does it halt from blank tape?
open claim: Not known.
explainer sections: ['structure', 'halting', 'shape']

external: {"tracker": {"class": "Cubic Mess"}, "dm_wordrun": {"pr": 61, "commit": "309a855", "date": "3 December 2026", "path": "Accelerations/WordRunReduction/M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "4 December 2026", "at": "309a855", "theorem": "BusyBeaver.M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC.is_word_run_cryptid", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "2f76c0e", "merge": "0d57e42", "date": "4 December 2026", "identical": false, "rechecked": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "axioms": [
levgram: pass=False K=1 depth=20 compression=3.2 family=None depths=[0, 3, 478, 87, 204, 47, 101, 17, 45, 16, 25, 7, 12, 1, 6, 1, 3, 0, 1, 0, 2]
auto-sweep.tsv: {'log10_steps': '16.572', 'macro_steps': '19499000', 'schedule': '1b@0', 'result': 'open', 'prev_deepest_claim_log10': '14.0'}
collatz-rules.tsv: {'K': '1b', 'log10_steps_30s_without': '15.4', 'log10_steps_30s_with': '15.4', 'collatz_rules': '0', 'collatz_jumps': '0', 'rules_checked_direct': '0', 'instances_checked': '0', 'mismatches': '0'}
affine-sweep.tsv: {'K': '1b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '12.88', 'macro': '1060000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '12.80', 'macro_2': '994000', 'status_2': '-'}
order-splits.tsv: {'K': '1', 'back': '1', 'log10_steps_without': '15.68', 'log10_steps_with_order_splits': '15.87'}
drain-jumps.tsv: {'K': '1', 'back': '1', 'log10_steps_g_30s': '15.6', 'log10_steps_j_30s': '15.6', 'drain_jumps': '0', 'cycles_in_them': '0'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '2841600', 'log10steps': '8.22', 'candidate_proofs': '5813', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '1b', 'sample': 'edge', 'macro': '8006656', 'log10steps': '15.44', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '506', 'N': '7681080', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '1/50', 'flip3': '0/50', 'unif': '7/50', 'iid': '13/50', 'markov': '11/50', 'lat1': '5/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '2/50', 'raw_signals': 'lattice: defects on lattice mod 2,3,5 never halt (lat1 10%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '1b', 'macro_15s': '74200000', 'log10_steps_15s': '18.262', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.315', 'nonzeros': '5_232', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '9', 'out_of_time': '3', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '1', 'sweep_back': '1', 'sweep_log10_30s': '14.50', 'w1_log10_5s': '13.29', 'w1_status': 'open', 'w2_log10_5s': '13.20', 'w2_status': 'open'}
drain-jumps-runlengths.tsv: {'K': '1', 'back': '1', 'macro': '6836000', 'log10_steps': '15.6', 'order_jumps': '105915', 'back_to_back_runs': '63648', 'mean_run': '1.66', 'max_run': '11', 'share_of_macro_in_order_jumps': '0.015', 'share_in_runs_ge4': '0.197', 'runs_of_doubling_rules': '8464'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
mention FAMILIES.md: …| [`1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC`](1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC/README.md) | open | Cubic Mess | - | F10 |  |…
mention LEADS-50(5 Dec): …| 20 | 1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC, 1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE, 1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB | Port F10's Lean list map (holdouts/F10-doubling: halts iff the map on block lists from [3, 1] gets stuck) to these block-halving (and, for the third, 3:1-cutting) machines, and run the equivalence screen among them. | Th…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
