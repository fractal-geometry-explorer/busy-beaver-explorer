# 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---

summary: A nested counter on blocks of (010)^n: at every visit of the head to the left end the first block loses 4 copies and the i-th loses 3*4^(i-1); when the first runs out, a wall phase turns the second block into the new first one, and a period-4 cycle at the right end keeps adding blocks.
family field: Base-4 drifting counter: blocks of (010)^n eaten at rates 4, 12, 48, 192, ... with a wall phase that reloads the first block  group: G01
verdict: The question is open. The tape is a list of blocks (010)^n separated by short walls (10)^s (s = 4, 5, 6 or 8) and, near the right end, by single 1s. Each time the head comes back to the left end in state C, the first block has lost 4 copies and the i-th block 3&middot;4i&minus;1 copies: a counter in base 4 whose digits are whole blocks. When the first block is down to 5 copies, a wall phase of s&minus;1 visits eats 3 copies per visit from the second block, which then becomes the new first block (seen: 48 &rarr; 17; predicted next: 792 &rarr; 773). The tail at the right end runs a cycle of four visits that adds one block of 4k-sized length. Shift rules are proved in Lean; the list rule is checked against the run. The halting condition at the level of the list is not identified yet.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/sqrt | [kernel] Shift rules over the (010) background | [trusted] No halt in the first 1011 steps | [trusted] No halt in the first 3.83&times;1019 steps (exact macro run) | [trusted] The list at the left-end visits | [trusted] No halt in the first 2.26&times;10139 steps (region-memo accelerator) | [heuristic] A deterministic counter, no sign of a halt | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The list rule is deterministic but has more cases than are written down here (a second form with (001)^n blocks, the walls of 5 and 6 near the tail); the halting condition at the level of the list is not identified.
explainer sections: ['counter', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}}
levgram: pass=True K=3 depth=21 compression=56.5 family=None depths=[0, 1550, 3815, 3647, 366, 316, 308, 302, 167, 78, 26, 66, 16, 40, 4, 9, 6, 4, 8, 3, 4, 1]
auto-sweep.tsv: {'log10_steps': '13.322', 'macro_steps': '26254000', 'schedule': '3b@0,3b:s@9238000,3b:as@21838000', 'result': 'open', 'prev_deepest_claim_log10': '139.4'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '10.61', 'macro': '1068000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '10.58', 'macro_2': '998000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '10772480', 'log10steps': '7.03', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '14614528', 'log10steps': '7.47', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '1:0', 'right_seg': '3:001', 'real': '0/1', 'flip1': '6/50', 'flip3': '7/50', 'unif': '50/50', 'iid': '35/50', 'markov': '8/50', 'lat1': '33/50', 'lat2': '0/50', 'lat3': '2/50', 'lat4': '0/50', 'lat5': '13/50', 'lat6': '1/50', 'raw_signals': 'lattice: defects on lattice mod 2 never halt (lat1 66%); gaps: seg 0 (p=1 sea 0): 98% of 127 defect gaps divisible by 3'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '115200000', 'log10_steps_15s': '14.716', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.019', 'nonzeros': '7_846', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '11.88', 'w1_log10_5s': '10.73', 'w1_status': 'open', 'w2_log10_5s': '10.64', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 3, "date": "2026-11-19", "digits": 140, "lead": "226752", "orient": "mir", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 41}
related same_table: 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF, 1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF
mention FAMILIES.md: …| [`1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---`](1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/README.md) | open | Skelet 1-like Class 1 | T40 (3) | F06 |  |…
mention followup/levgram.md: …| 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- | - | 3 | 21 | 57 | 2.04 | G01 |…
mention followup/attractor-lap.md: …## 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---: technique does not apply as is…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
