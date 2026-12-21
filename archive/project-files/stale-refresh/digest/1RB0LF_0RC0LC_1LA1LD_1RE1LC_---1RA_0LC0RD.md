# 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD

summary: The tape is the seven-cell word 0101111 repeated, cut into long runs in different phases by short defects; the sweeps carry runs across in one go and slowly move and lengthen them, and the run lengths look irregular.
family field: periodic word with phase defects  group: G10
verdict: The question is open. Almost the whole tape is the seven-cell word 0101111 (five 1s) in one of its seven phases. Long runs of it are separated by a handful of short defects. Two crossings of a run are proved in Lean. The defects' dynamics, and with it halting (E reading a 0), is not understood.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.53&times;1019 steps (exact macro run) | [heuristic] Growth shape: power/sqrt | [kernel] Crossing a run | [heuristic] Runs and defects | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The machine halts only when E reads a 0. E is entered from D on a 0 (writing 1, moving right), and the sweeps run the zigzag D, C, A, E through the defects. A halt would need a defect shape not seen so far. Ruling it out needs the defect dynamics. CTL (windows of 2 to 5 cells) and NGramCPS (widths 2 to 8, history, LRU) fail.
explainer sections: ['runs', 'dyn', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB0LF_0RC0LC_1LA1LD_1RE1LC_HHH1RA_0LC0RD.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RB0LF_0RC0LC_1LA1LD_1RE1LC_HHH1RA_0LC0RD.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=False K=7 depth=18 compression=5.2 family=None depths=[0, 1147, 1622, 2094, 2056, 2069, 1261, 562, 291, 130, 63, 40, 30, 18, 10, 13, 8, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.505', 'macro_steps': '21397000', 'schedule': '8b3@0,12b@9287000,12b3@13252000,12b3:a@17062000,12b@21110000', 'result': 'open', 'prev_deepest_claim_log10': '19.2'}
affine-sweep.tsv: {'K': '5b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.05', 'macro': '1522000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.01', 'macro_2': '1388000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '589824', 'log10steps': '5.85', 'candidate_proofs': '11', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '13602816', 'log10steps': '7.48', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '11/50', 'flip3': '24/50', 'unif': '50/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '50/50', 'lat2': '20/50', 'lat3': '50/50', 'lat4': '33/50', 'lat5': '49/50', 'lat6': '23/50'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '7402', 'carries': '36', 'longest_carry': '16', 'letters': '41', 'four_grams': '112', 'out_conflicts_r0': '2', 'out_conflicts_r16': '0', 'in_conflicts_r0': '7', 'in_conflicts_r16': '0'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '143000000', 'log10_steps_15s': '9.092', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '42037', 'sec': '8.0', 'nonzeros': '984', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '1', 'out_of_time': '11', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '5', 'sweep_back': '1', 'sweep_log10_30s': '7.65', 'w1_log10_5s': '7.15', 'w1_status': 'open', 'w2_log10_5s': '7.17', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 6, "date": "2026-11-19", "digits": 8, "lead": "856428", "orient": "mir", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 59}
related same_table: 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD
mention FAMILIES.md: …| [`1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`](1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/README.md) | open | Skelet 1-like Class 1 | T93 (2) | F06 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
