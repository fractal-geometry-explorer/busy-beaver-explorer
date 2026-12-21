# 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---

summary: Keeps a list of blocks in two spellings, solid 1^n and sparse (10)^k with k = floor(n/2)+1, flipping between them on each pass, while an inner bouncer (a 00 marker moving through the 10-runs) reshuffles the block lengths; open.
family field: two-representation block list (1^n blocks <-> (10)^k blocks) with an inner bouncer  group: G07
verdict: The question is open. The tape is a list of blocks that the machine rewrites between a solid spelling (blocks of 1s) and a sparse one (runs of 10); the flip is understood, the reshuffling of the lengths in between is not.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.10&times;1019 steps (exact macro run) | [trusted] No halt in the first 4.79&times;10177 steps (region-memo accelerator) | [heuristic] Growth shape: fixed/sqrt | [kernel] Shift rules | [kernel] Shift rules | [kernel] Shift rules | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. It halts exactly when state F reads a 1; whether the reshuffled lists ever produce that is the open question.
explainer sections: ['spellings', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}, "dm_stack": {"pr": 58, "commit": "84769e6", "date": "3 December 2026", "path": "Accelerations/StackReduction/M_1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RCHHH.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RCHHH.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "7089d03", "date": "4 December 2026", "identical": true}}}
levgram: pass=True K=2 depth=21 compression=42.3 family=None depths=[0, 1, 7, 3647, 1812, 8, 909, 446, 1, 224, 111, 2, 54, 24, 0, 15, 5, 1, 0, 1, 0, 1]
auto-sweep.tsv: {'log10_steps': '12.633', 'macro_steps': '19709000', 'schedule': '2b@0,4b@9949000,4b:o@12939000,4b:a@16333000', 'result': 'open', 'prev_deepest_claim_log10': '177.7'}
affine-sweep.tsv: {'K': '2', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '9.72', 'macro': '1020000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '9.67', 'macro_2': '984000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '10934272', 'log10steps': '7.04', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '6490112', 'log10steps': '11.28', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '506', 'N': '7681080', 'left_seg': '1:1', 'right_seg': '2:10', 'real': '0/1', 'flip1': '14/50', 'flip3': '30/50', 'unif': '46/50', 'iid': '38/50', 'markov': '0/50', 'lat1': '39/50', 'lat2': '15/50', 'lat3': '26/50', 'lat4': '2/50', 'lat5': '9/50', 'lat6': '11/50', 'raw_signals': 'order: markov never halts but iid does (76%)'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '6118', 'carries': '20', 'longest_carry': '4', 'letters': '28', 'four_grams': '88', 'out_conflicts_r0': '4', 'out_conflicts_r16': '1', 'in_conflicts_r0': '5', 'in_conflicts_r16': '0'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '121200000', 'log10_steps_15s': '14.632', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.517', 'nonzeros': '11_436', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '9', 'out_of_time': '1', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '0', 'sweep_log10_30s': '10.84', 'w1_log10_5s': '10.28', 'w1_status': 'open', 'w2_log10_5s': '10.26', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 4, "date": "2026-11-18", "digits": 178, "lead": "479342", "orient": "fwd", "result": "running", "seconds": 1201, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 17}
related same_table: 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---, 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---, 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---
mention FAMILIES.md: …| [`1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---`](1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---/README.md) | open | Skelet 1-like Class 1 | T16 (4) | F06 |  |…
mention followup/deepmind-pairstack.md: …| `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---` | 1-runs, separators 1..1, stride 1 | - | - | 9 | 10.6 | yes |…
mention followup/levgram.md: …| 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC--- | - | 2 | 21 | 42 | 2.03 | G07 |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
