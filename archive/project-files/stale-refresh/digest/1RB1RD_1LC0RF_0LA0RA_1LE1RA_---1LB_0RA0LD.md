# 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD

summary: A list of blocks of 0111110 separated by digits 0 1^9 0, 0 1^3 0 or 0 1^7 0, rewritten by 7-cell sweeps; block sizes change irregularly (7782, 3734, 4744, 2189, 27, 1381, 993, 150 at step 5.6*10^9) and the width grows like 2*sqrt(t). Counter-like with several digit kinds; halting open.
family field: block counter with several separator digits  group: G10
verdict: The question is open. With p = 0111110, at the right extensions the tape is a list of blocks p^x separated by short separators 0 1^9 0, 0 1^3 0 or q = 0 1^7 0, which behave like digits. The sweeps over 7-cell words are proved in Lean. The blocks grow, shrink and split irregularly; the width grows like 2&middot;&radic;t. The rule is not known.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.96&times;1019 steps (exact macro run) | [heuristic] Growth shape: power/sqrt | [kernel] Sweep rules | [heuristic] Blocks and digits | [heuristic] Square-root width | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The decider pipeline of bbchallenge left it open; no proof either way is recorded here yet.
explainer sections: ['blocks', 'change', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=False K=7 depth=19 compression=5.4 family=None depths=[0, 1147, 1625, 2118, 2015, 2044, 1359, 540, 250, 138, 78, 39, 31, 23, 14, 13, 3, 5, 2, 1]
auto-sweep.tsv: {'log10_steps': '8.527', 'macro_steps': '21096000', 'schedule': '8b2@0,12b@5702000,12b:a@9694000,12b@13723000,12b2@18066000', 'result': 'open', 'prev_deepest_claim_log10': '19.3'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.06', 'macro': '1272000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.07', 'macro_2': '1302000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '479232', 'log10steps': '5.74', 'candidate_proofs': '10', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '13964288', 'log10steps': '7.49', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '7:1110011', 'right_seg': '1:1', 'real': '0/1', 'flip1': '7/50', 'flip3': '14/50', 'unif': '50/50', 'iid': '30/50', 'markov': '0/50', 'lat1': '32/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,3,5 never halt (lat1 64%); order: markov never halts but iid does (60%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '153200000', 'log10_steps_15s': '9.121', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '40042', 'sec': '8.001', 'nonzeros': '868', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '1', 'out_of_time': '11', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.65', 'w1_log10_5s': '7.24', 'w1_status': 'open', 'w2_log10_5s': '7.25', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 3, "date": "2026-11-19", "digits": 8, "lead": "328708", "orient": "fwd", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 119}
related same_table: 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD
mention FAMILIES.md: …| [`1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`](1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/README.md) | open | Skelet 1-like Class 1 | T93 (2) | F06 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
