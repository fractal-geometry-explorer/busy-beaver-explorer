# 1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE

summary: Its tape is a chain of long alternating blocks separated by single 1s; blocks are halved, one half merging into the next block, until one block is left, and then it is split again. Accelerated run: no halt in 9.05e21 steps.
family field: chain of alternating blocks, halved and merged  group: G13
verdict: The question is open. Lean proves no halt in the first 10,000 steps by the kernel alone and in the first 107 with native_decide; the C simulator finds no halt in the first 109 steps; an exact macro simulator (blocks of 16 cells) finds no halt in the first 1012 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: power/power | [trusted] No halt in the first 1012 steps | [trusted] No halt in the first 9.05&middot;1021 steps (accelerated run, blocks of 2 and a back symbol) | [heuristic] Alternating blocks halved and merged | [trusted] The halting state, seen from the run | [open] Does it halt from blank tape?
open claim: Not known.
explainer sections: ['structure', 'halting', 'shape']

external: {"tracker": {"class": "Cubic Mess"}, "dm_stack": {"pr": 57, "commit": "477ddee", "date": "2 December 2026", "path": "Accelerations/StackReduction/M_1RB1RD_1LC0LE_1RA0LB_1RBHHH_0LF0RC_0RA1LE.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB1RD_1LC0LE_1RA0LB_1RBHHH_0LF0RC_0RA1LE.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "6956fc5", "date": "4 December 2026", "identical": true}}}
levgram: pass=False K=2 depth=10 compression=176.6 family=None depths=[0, 286, 431, 33124, 381, 257, 103, 12, 7, 1, 1]
auto-sweep.tsv: {'log10_steps': '17.593', 'macro_steps': '18247000', 'schedule': '2b3@0', 'result': 'open', 'prev_deepest_claim_log10': '14.8'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '12.72', 'macro': '706000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '12.72', 'macro_2': '706000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '524288', 'log10steps': '5.72', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2b3', 'sample': 'edge', 'macro': '6351872', 'log10steps': '16.22', 'candidate_proofs': '1482', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '2:10', 'right_seg': '2:01', 'real': '0/1', 'flip1': '14/50', 'flip3': '43/50', 'unif': '50/50', 'iid': '50/50', 'markov': '0/50', 'lat1': '50/50', 'lat2': '46/50', 'lat3': '18/50', 'lat4': '14/50', 'lat5': '8/50', 'lat6': '5/50', 'raw_signals': 'order: markov never halts but iid does (100%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '100000000', 'log10_steps_15s': '19.736', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.701', 'nonzeros': '3_390', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '14.18', 'w1_log10_5s': '13.26', 'w1_status': 'open', 'w2_log10_5s': '13.30', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
mention FAMILIES.md: …| [`1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`](1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/README.md) | open | Cubic Mess | T110 (2) | F10 |  |…
mention followup/deepmind-pairstack.md: …| `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | 1-runs, separators 1..1, stride 1 | - | exact macro | 17.593 | 10.2 |  |…
mention LEADS-50(5 Dec): …| 20 | 1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC, 1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE, 1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB | Port F10's Lean list map (holdouts/F10-doubling: halts iff the map on block lists from [3, 1] gets stuck) to these block-halving (and, for the third, 3:1-cutting) machines, and run the equivalence screen among them. | Their summaries ("the last block is halved ov…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
