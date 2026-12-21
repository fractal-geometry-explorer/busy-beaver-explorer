# 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF

summary: The tape is blocks of 1s separated by single 0s, with block lengths roughly doubling from left to right (97, 198, 397, 795, ...); sweeps merge neighbouring blocks and split them again in an irregular way. Accelerated run: no halt in 1.94e22 steps.
family field: merging and splitting blocks of 1s (chaotic, potential Cryptid)  group: G10
verdict: Open. Listed on the bbchallenge wiki as a potential Cryptid (chaotic). The tape is a handful of blocks of 1s separated by single 0s; the blocks merge and split, often in near-doubling chains, with no rule found. Both ends grow slowly (4,515 cells in 109 steps). Lean proves (closure by native_decide) that any halt happens within six cells of the left end.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.94&middot;1022 steps (accelerated run, blocks of 1 and a back symbol) | [heuristic] Growth shape: power/sqrt | [heuristic] The structure of the run | [native] Halting only next to the left end | [open] Does it halt from blank tape?
open claim: Not known. No closed rule set has been found; see the README for what a proof would need.
explainer sections: ['structure', 'halting', 'shape']

external: {"tracker": {"class": "Cubic Mess"}, "deepmind": {"kind": "reduction", "path": "Accelerations/M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF.lean", "how": "Stacked"}, "dm_stack": {"pr": 58, "commit": "fdfcc90", "date": "3 December 2026", "path": "Accelerations/StackReduction/M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "4 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "7089d03",
families.json: R15 Collatz-like maps and cryptids (parked) {"m": "1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF", "id": 118184, "st": "open", "tc": "Cubic Mess", "old": "F12", "set": "T245", "set_size": 1, "folder": "holdouts/1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF", "pr": [], "map": false, "dm": "reduction"}
levgram: pass=False K=1 depth=27 compression=5.1 family=R15 depths=[0, 5355, 251, 2495, 0, 1527, 28, 641, 94, 353, 81, 163, 42, 78, 17, 48, 4, 13, 2, 7, 0, 4, 0, 3, 0, 2, 0, 1]
auto-sweep.tsv: {'log10_steps': '13.914', 'macro_steps': '7486000', 'schedule': '3b2@0,3b2:s@4717000,3b@6202000', 'result': 'open', 'prev_accel_log10': '22.29', 'prev_deepest_claim_log10': '22.3'}
affine-sweep.tsv: {'K': '1b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '12.63', 'macro': '958000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '12.68', 'macro_2': '1000000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '3276800', 'log10steps': '13.82', 'candidate_proofs': '29', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '1b', 'sample': 'edge', 'macro': '7048192', 'log10steps': '15.14', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '7/50', 'flip3': '3/50', 'unif': '50/50', 'iid': '1/50', 'markov': '4/50', 'lat1': '33/50', 'lat2': '2/50', 'lat3': '3/50', 'lat4': '2/50', 'lat5': '1/50', 'lat6': '3/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '1b', 'macro_15s': '85000000', 'log10_steps_15s': '18.301', 'status_15s': 'open', 'K_240s': '1b', 'macro_240s': '1948800000', 'log10_steps_240s': '22.290', 'status_240s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.608', 'nonzeros': '5_511', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '5', 'out_of_time': '7', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '1', 'sweep_back': '1', 'sweep_log10_30s': '14.42', 'w1_log10_5s': '13.02', 'w1_status': 'open', 'w2_log10_5s': '12.90', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F12"}
mention FAMILIES.md: …| [`1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF`](1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF/README.md) | open | Cubic Mess | - | F12 | DeepMind: reduction |…
mention followup/iterated-quick-sim.md: …| `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF` | 10^20.97 (rleaccel.cpp, K 2) | 10^22.29 (K 1, back) |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
