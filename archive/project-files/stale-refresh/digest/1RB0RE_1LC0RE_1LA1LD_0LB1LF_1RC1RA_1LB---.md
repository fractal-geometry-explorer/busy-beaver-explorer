# 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---

summary: A list of blocks of ones that are rewritten as copies of 10 and back on each sweep; between visits to the left end block i shrinks by about 2^(i+2), a base-2 counter on block lengths with irregular refills.
family field: base-2 counter on block lengths (block list)  group: G06
verdict: The question is open. The tape is a list of blocks. On the way right the head rewrites them as copies of 10, and on the way left it turns them back into ones. Each time the head reaches the left end, block i has lost about 2i+2 ones: the list counts like the digits of a binary counter, refilling blocks that run low. Lean proves the three shift rules of the sweeps. The list map, with its refills, has not been worked out.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 2.11&times;1019 steps (exact macro run) | [kernel] Shift rules of the sweeps | [trusted] Lists at the left end | [trusted] The law between refills | [trusted] No halt in the first 7.42&times;10176 steps (region-memo accelerator) | [heuristic] A binary counter with refills | [open] Does it halt from blank tape? | [kernel] Halts together with 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---, given one condition | [trusted] Related holdouts
open claim: Not known. The machine halts if F reads a 1.
explainer sections: ['words', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}, "dm_stack": {"pr": 58, "commit": "84769e6", "date": "3 December 2026", "path": "Accelerations/StackReduction/M_1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LBHHH.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LBHHH.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "7089d03", "date": "4 December 2026", "identical": true}}}
levgram: pass=True K=4 depth=24 compression=43.9 family=None depths=[0, 2, 3881, 32, 3027, 1942, 1444, 499, 28, 239, 256, 178, 115, 87, 30, 9, 11, 16, 10, 4, 6, 1, 1, 0, 1]
auto-sweep.tsv: {'log10_steps': '12.826', 'macro_steps': '22034000', 'schedule': '2b2@0,4b@8388000,4b:o@12155000,4b@15824000,4b:a@19444000', 'result': 'open', 'prev_deepest_claim_log10': '176.9'}
affine-sweep.tsv: {'K': '2b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '10.08', 'macro': '1154000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '10.08', 'macro_2': '1144000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '11576320', 'log10steps': '7.06', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '7404544', 'log10steps': '11.43', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '2:01', 'right_seg': '1:1', 'real': '0/1', 'flip1': '12/50', 'flip3': '21/50', 'unif': '44/50', 'iid': '38/50', 'markov': '3/50', 'lat1': '36/50', 'lat2': '20/50', 'lat3': '30/50', 'lat4': '4/50', 'lat5': '10/50', 'lat6': '12/50'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '6136', 'carries': '20', 'longest_carry': '4', 'letters': '27', 'four_grams': '86', 'out_conflicts_r0': '4', 'out_conflicts_r16': '1', 'in_conflicts_r0': '5', 'in_conflicts_r16': '0'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '116200000', 'log10_steps_15s': '14.550', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.136', 'nonzeros': '8_756', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '9', 'out_of_time': '1', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '1', 'sweep_log10_30s': '11.30', 'w1_log10_5s': '10.31', 'w1_status': 'open', 'w2_log10_5s': '10.26', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 4, "date": "2026-11-18", "digits": 177, "lead": "742812", "orient": "mir", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 19}
related same_table: 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---, 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---, 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---
mention EQUIVALENCES.md: …| 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- / 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- (F06) | `0101` near the right end | 64 | the second item list is the first with one item 2 longer (all 2·10^7 sweeps checked on the item model of the first machine); that item drifts into the far-end items where a halt would be decided, so this coupling probably breaks before it matters |…
mention FAMILIES.md: …| [`1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---`](1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---/README.md) | open | Skelet 1-like Class 1 | T16 (4) | F06 |  |…
mention followup/deepmind-pairstack.md: …| `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` | 1-runs, separators 1..1, stride 1 | - | - | 9 | 8.4 | yes |…
mention followup/levgram.md: …| 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- | - | 4 | 24 | 44 | 2.03 | G06 |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
