# 1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA

summary: A bouncer whose right part is long runs of the pairs 10 separated by the defect 111 0101, and whose left part is a period-20 structure followed by a period-10 comb; the runs on the right grow and split unevenly, with no known rule.
family field: bouncer with 10 domains, periodic left part  group: G10
verdict: The question is open. The head sweeps the whole tape. To the right the tape is long domains of 10 separated by short defects 111 0101 or 111 (01)^4; to the left a repeating structure of period about 20 and a comb of period 10. The rightward sweeps over 10 and 1011 are proved shift rules; the evolution of the domains is not known. Lean proves no halt in the first 10,000 steps by the kernel alone and in the first 107 with native_decide, and proves the shift rules of the sweeps (lean/Rules.lean); the C simulator finds no halt in the first 109 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 9.66·1015 steps (accelerated run) | [heuristic] Growth shape: power/sqrt | [kernel] Shift rules of the sweeps | [heuristic] Domains of 10 on the right | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The machine halts on C0, reached as 0 B&gt;0 (B reads 0 with a 0 to its left, and moves onto it). Inside a domain of 10 the sweeps never do that; whether a defect ever does is open.
explainer sections: ['tape', 'seen', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Quadratic Mess"}, "dm_stack": {"pr": 58, "commit": "84769e6", "date": "3 December 2026", "path": "Accelerations/StackReduction/M_1RB1RE_0LC1RF_HHH1LD_1LE0LD_1LA1LB_1RF0RA.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB1RE_0LC1RF_HHH1LD_1LE0LD_1LA1LB_1RF0RA.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "7089d03", "date": "4 December 2026", "identical": true}}}
levgram: pass=False K=2 depth=63 compression=13.3 family=None depths=[0, 2191, 967, 505, 939, 483, 13, 8, 18, 12, 18, 114, 99, 16, 7, 1755, 3, 10, 386, 48, 4, 1, 264, 2, 1, 1, 4, 0, 0, 1, 5, 7, 3, 4, 0, 1, 0, 0, 0, 0, 5, 6, 2, 3, 0, 0, 8, 1, 10, 0, 6, 5, 1, 3, 0, 4, 0, 5, 0, 3, 8, 7, 5, 3]
auto-sweep.tsv: {'log10_steps': '10.316', 'macro_steps': '6567000', 'schedule': '8b2@0', 'result': 'open', 'prev_deepest_claim_log10': '16.0'}
affine-sweep.tsv: {'K': '3b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.86', 'macro': '1402000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.76', 'macro_2': '1098000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '314368', 'log10steps': '5.5', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '4699136', 'log10steps': '6.96', 'candidate_proofs': '270', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '2:01', 'right_seg': '4:1011', 'real': '0/1', 'flip1': '12/50', 'flip3': '20/50', 'unif': '50/50', 'iid': '50/50', 'markov': '0/50', 'lat1': '50/50', 'lat2': '14/50', 'lat3': '50/50', 'lat4': '18/50', 'lat5': '50/50', 'lat6': '15/50', 'raw_signals': 'order: markov never halts but iid does (100%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '141200000', 'log10_steps_15s': '12.679', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '37886', 'sec': '8.001', 'nonzeros': '1_840', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '9', 'out_of_time': '3', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '3', 'sweep_back': '1', 'sweep_log10_30s': '7.44', 'w1_log10_5s': '7.00', 'w1_status': 'open', 'w2_log10_5s': '6.98', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
related same_table: 1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA
mention FAMILIES.md: …| [`1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`](1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA/README.md) | open | Quadratic Mess | T104 (2) | F10 |  |…
mention followup/deepmind-pairstack.md: …`1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`. In both, every run of 0s has length 1 mod 3.…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
