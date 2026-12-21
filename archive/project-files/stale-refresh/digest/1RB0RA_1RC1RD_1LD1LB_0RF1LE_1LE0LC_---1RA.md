# 1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA

summary: A bouncer whose left part is long domains of the pairs 01 separated by the defect 1010 111, and whose right part is a period-10 comb ending in a periodic tail; the domain lengths and the comb change from sweep to sweep with no known rule.
family field: bouncer with 01 domains and a period-10 comb  group: G10
verdict: The question is open. The head sweeps the whole tape. To the left the tape is long domains of 01 (written 0111 after a rightward sweep), separated by the defect 1010 111; to the right a long period-10 comb, then a short periodic tail. The leftward sweeps over all of these are proved shift rules; how the domains and the comb change has not been found. Lean proves no halt in the first 10,000 steps by the kernel alone and in the first 107 with native_decide, and proves the shift rules of the sweeps (lean/Rules.lean); the C simulator finds no halt in the first 109 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.20·1017 steps (accelerated run) | [heuristic] Growth shape: power/sqrt | [kernel] Shift rules of the sweeps | [heuristic] Domains of 01 and a comb | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The machine halts on F0, reached as D&gt;0 0 (D reads 0, moves right onto a 0). The sweeps never produce it inside a domain or the comb; whether a defect or the tail ever does is open.
explainer sections: ['tape', 'seen', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Quadratic Mess"}, "dm_stack": {"pr": 58, "commit": "84769e6", "date": "3 December 2026", "path": "Accelerations/StackReduction/M_1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_HHH1RA.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_HHH1RA.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "7089d03", "date": "4 December 2026", "identical": true}}}
levgram: pass=False K=4 depth=63 compression=14.8 family=None depths=[0, 0, 1, 2540, 29, 2622, 12, 30, 15, 60, 19, 61, 50, 341, 23, 326, 218, 908, 910, 30, 119, 14, 8, 82, 137, 11, 123, 11, 16, 11, 18, 9, 7, 12, 3, 2, 6, 5, 4, 3, 1, 3, 2, 2, 2, 0, 0, 1, 2, 0, 0, 3, 0, 1, 0, 3, 2, 0, 0, 1, 2, 3, 0, 1]
auto-sweep.tsv: {'log10_steps': '10.423', 'macro_steps': '7339000', 'schedule': '8b@0,8b:o@7095000', 'result': 'open', 'prev_deepest_claim_log10': '17.1'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.11', 'macro': '1212000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.10', 'macro_2': '1194000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '348160', 'log10steps': '5.54', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '3956736', 'log10steps': '6.87', 'candidate_proofs': '260', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '503', 'N': '7590270', 'left_seg': '4:1101', 'right_seg': '1:1', 'real': '0/1', 'flip1': '15/50', 'flip3': '22/50', 'unif': '50/50', 'iid': '50/50', 'markov': '0/50', 'lat1': '46/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,3,5 never halt (lat1 92%); order: markov never halts but iid does (100%); gaps: seg 1 (p=1 sea 1): 98% of 199 defect gaps divisible by 2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '130400000', 'log10_steps_15s': '12.857', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '37582', 'sec': '8.001', 'nonzeros': '2_010', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.71', 'w1_log10_5s': '7.24', 'w1_status': 'open', 'w2_log10_5s': '7.25', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
related same_table: 1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA
mention FAMILIES.md: …| [`1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA`](1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA/README.md) | open | Quadratic Mess | T104 (2) | F10 |  |…
mention followup/deepmind-pairstack.md: …The one exception with arithmetic content is the stride-3 pair `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` and…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
