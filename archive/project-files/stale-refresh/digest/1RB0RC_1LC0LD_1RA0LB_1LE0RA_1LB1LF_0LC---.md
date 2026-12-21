# 1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---

summary: A list of blocks (10)^n separated by 01100: a bouncer at the left end moves units between the first few blocks and adds 2 cells per round trip, while older blocks further right stay as periodic fossils of earlier phases; the right end is visited only in rare phases. Accelerated run: no halt in 2.10e11 steps.
family field: block list + bouncer  group: G02
verdict: The question is open. The tape is a list of blocks (10)^n; the shift rules over blocks are proved in Lean, the block dynamics are only observed, and nothing found says whether the halting transition (F on a 1) can fire.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] Shift rules over the blocks | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/sqrt | [trusted] No halt in 1010 steps | [trusted] No halt in the first 2.10&middot;1011 steps (accelerated run, blocks of 6 and a back symbol) | [trusted] No closed tape language from windows up to 7 | [heuristic] Blocks and fossils | [heuristic] Where a halt would come from | [open] Does it halt? | [trusted] Related holdouts
open claim: Not known; the rule by which the first blocks trade units, and the rare phases that reach the right end, are not decoded.
explainer sections: ['tape', 'dynamics', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Chaotic Bell Class 3"}, "dm_stack": {"pr": 58, "commit": "84769e6", "date": "3 December 2026", "path": "Accelerations/StackReduction/M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LCHHH.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LCHHH.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "7089d03", "date": "4 December 2026", "identical": true}}}
families.json: R03 Blocks of 10s split by 01100: one table core with cursors that triple blocks {"m": "1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---", "id": 95984, "st": "open", "tc": "Chaotic Bell Class 3", "old": "F01", "set": "T3", "set_size": 12, "folder": "holdouts/1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---", "pr": [], "map": false, "dm": ""}
levgram: pass=False K=2 depth=63 compression=22.3 family=R03 depths=[0, 33, 30473, 30448, 5, 12465, 25, 12421, 31, 5458, 5440, 1, 4373, 11, 4335, 23, 2835, 2827, 2, 1832, 11, 1805, 18, 1452, 1446, 2, 1834, 7, 1809, 14, 1455, 1448, 0, 1832, 7, 1808, 15, 1455, 1447, 1, 1832, 6, 1809, 15, 1454, 1448, 1, 712, 7, 692, 13, 605, 599, 0, 492, 7, 472, 14, 525, 518, 1, 238, 5, 218]
auto-sweep.tsv: {'log10_steps': '10.494', 'macro_steps': '20715000', 'schedule': '4b@0,12b@8426000,12b:a@12237000,12b2@16300000,12b2:o@20326000', 'result': 'open', 'prev_deepest_claim_log10': '10.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '8.83', 'macro': '1048000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '8.83', 'macro_2': '1044000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14133248', 'log10steps': '7.15', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '13436928', 'log10steps': '10.46', 'candidate_proofs': '5', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '1:1', 'right_seg': '7:0010011', 'real': '0/1', 'flip1': '0/50', 'flip3': '1/50', 'unif': '31/50', 'iid': '26/50', 'markov': '2/50', 'lat1': '25/50', 'lat2': '31/50', 'lat3': '30/50', 'lat4': '24/50', 'lat5': '15/50', 'lat6': '16/50'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '4719', 'carries': '16', 'longest_carry': '6', 'letters': '25', 'four_grams': '84', 'out_conflicts_r0': '4', 'out_conflicts_r16': '0', 'in_conflicts_r0': '0', 'in_conflicts_r16': '0'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '151200000', 'log10_steps_15s': '10.546', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '7.835', 'nonzeros': '1_058', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '4', 'out_of_time': '8', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '10.42', 'w1_log10_5s': '8.89', 'w1_status': 'open', 'w2_log10_5s': '8.81', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---, 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---, 1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---
mention FAMILIES.md: …| [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---`](1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F01 |  |…
mention followup/deepmind-pairstack.md: …| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---` | 0-runs, separators 1..3, stride 1 | No1111 | - | 9 | 10.5 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
