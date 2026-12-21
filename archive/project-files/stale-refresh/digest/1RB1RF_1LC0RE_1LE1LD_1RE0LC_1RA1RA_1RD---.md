# 1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---

summary: A two-level counter: blocks of 2 at the right end grow by one per round in doubling time while an 11 walks left through a list of 5s; rebuilt at 2e5, 1.1e7, 1.8e8 steps; open. Accelerated run: no halt in 1.27e10 steps.
family field: two-level block counter (fast tail of 2s, walker in a list of 5s, rebuilds)  group: G12
verdict: The question is open. A two-level counter: blocks of 2 at the right end grow by one per round in doubling time while an 11 walks left through a list of 5s; rebuilt at 2e5, 1.1e7, 1.8e8 steps; open.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [kernel] Three rounds of the run, for any tape further left | [trusted] No halt in 109 steps; rebuilds | [trusted] No halt in the first 1.27&middot;1010 steps (accelerated run, blocks of 3 and a back symbol) | [heuristic] Two-level counter | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. See the heuristic claims above for what a halt would need.
explainer sections: ['blocks', 'halt', 'shape', 'related-machines']

external: {"tracker": {"class": "Shift-overflow counter"}, "dm_stack": {"pr": 57, "commit": "477ddee", "date": "2 December 2026", "path": "Accelerations/StackReduction/M_1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RDHHH.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RDHHH.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "6956fc5", "date": "4 December 2026", "identical": true}}}
families.json: R02 Clock and word: a block grows in doubling time while a word map runs 2^k times {"m": "1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---", "id": 27795, "st": "open", "tc": "Shift-overflow counter", "old": "F02", "set": "T62", "set_size": 2, "folder": "holdouts/1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---", "pr": [], "map": false, "dm": ""}
levgram: pass=False K=1 depth=60 compression=1.1 family=R02 depths=[0, 1, 0, 1, 20, 0, 2, 1, 6, 1, 1, 0, 2, 0, 2, 10, 1, 1, 3, 0, 4, 0, 0, 0, 6, 0, 1, 1, 3, 1, 1, 0, 1, 0, 2, 0, 2, 0, 0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.497', 'macro_steps': '7504000', 'schedule': '3b3@0,12b3@6083000,12b3:o@6732000,12b3@7363000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '3b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.04', 'macro': '1564000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.03', 'macro_2': '1542000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '2554880', 'log10steps': '6.41', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '10532864', 'log10steps': '7.4', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '272', 'N': '2219520', 'left_seg': '1:1', 'right_seg': '3:010', 'real': '0/1', 'flip1': '13/50', 'flip3': '34/50', 'unif': '50/50', 'iid': '49/50', 'markov': '45/50', 'lat1': '49/50', 'lat2': '48/50', 'lat3': '31/50', 'lat4': '46/50', 'lat5': '46/50', 'lat6': '12/50', 'raw_signals': 'gaps: seg 0 (p=1 sea 1): 100% of 15 defect gaps divisible by 3'}
rleaccel-cpp-sweep.tsv: {'K_15s': '3b', 'macro_15s': '137400000', 'log10_steps_15s': '8.853', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.039', 'nonzeros': '151', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '11', 'out_of_time': '0', 'hung': '1', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '3', 'sweep_back': '1', 'sweep_log10_30s': '7.62', 'w1_log10_5s': '7.16', 'w1_status': 'open', 'w2_log10_5s': '7.25', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "B", "M": "1", "E": "0", "D1": "011", "q2": "D", "M2": "1", "F": "1", "D0": "010", "cnt": 295438, "nmax": 15}}, "family": "F02"}
related same_table: 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB
mention FAMILIES.md: …| [`1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---`](1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/README.md) | open | Shift-overflow counter | T62 (2) | F02 |  |…
mention followup/deepmind-pairstack.md: …| `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` | 1-runs, separators 1..1, stride 1 | - | - | 9 | 6.1 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
