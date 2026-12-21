# 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA

summary: Two-sided bouncer on a tape of alternating 1 0 1 0 stretches broken by short defects (00, 11, 111); the defects move and multiply irregularly. Open. Accelerated run: no halt in 5.30e9 steps.
family field: alternating background with disordered defects (two-sided bouncer)  group: G08
verdict: The question is open. Lean proves two crossings the run uses and the situations that lead to a halt (kernel), and no halt in the first 107 steps (native_decide); the C simulator finds no halt in 109 steps. What it does. The head sweeps the whole tape. The background is the alternating word 1010&hellip;, broken every few cells by a defect (00, 11, 111, &hellip;). The sweeps move the background past the head unchanged in shape (A carrying a 1 turns 01 into 10; B turns 0101 into 1010) and rearrange the defects; their pattern has no visible order. Where a halt would come from. Only D reading a 0 halts; D is entered from C reading a 0, so 0 C&gt;0 halts. In 2&middot;108 steps D always reads a 1.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 5.30&middot;109 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] Growth shape: sqrt/sqrt | [kernel] Shift rules | [kernel] The halting situations | [trusted] D never reads a 0 in 2&middot;108 steps | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. The defects behave chaotically; NGramCPS with n &le; 10 and window CTL with K &le; 7 leave it open.
explainer sections: ['background', 'halt', 'shape']

external: {"tracker": {"class": "Spaghetti"}, "dm_stack": {"pr": 57, "commit": "477ddee", "date": "2 December 2026", "path": "Accelerations/StackReduction/M_1RB0LB_1RC1LE_1LD0RF_HHH1LB_0LA0LC_1LB1RA.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB0LB_1RC1LE_1LD0RF_HHH1LB_0LA0LC_1LB1RA.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "6956fc5", "date": "4 December 2026", "identical": true}}}
levgram: pass=False K=1 depth=62 compression=4.4 family=None depths=[0, 0, 1187, 2, 2374, 0, 1186, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 594, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.037', 'macro_steps': '2097000', 'schedule': '8b3@0,10b2@723000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.20', 'macro': '640000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.17', 'macro_2': '606000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '2499584', 'log10steps': '6.4', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '4243456', 'log10steps': '7.11', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '2:01', 'real': '0/1', 'flip1': '0/50', 'flip3': '2/50', 'unif': '48/50', 'iid': '38/50', 'markov': '11/50', 'lat1': '43/50', 'lat2': '16/50', 'lat3': '15/50', 'lat4': '17/50', 'lat5': '16/50', 'lat6': '24/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '26400000', 'log10_steps_15s': '8.801', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '43934', 'sec': '8.0', 'nonzeros': '1_019', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '3', 'out_of_time': '9', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.24', 'w1_log10_5s': '7.25', 'w1_status': 'open', 'w2_log10_5s': '7.31', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
mention FAMILIES.md: …| [`1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA`](1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA/README.md) | open | Spaghetti | - | F11 |  |…
mention SPAGHETTI_CROSSINGS.md: …| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | 904 / 262512 / 240953 | 880 / 126883 / 116431 | 122 / 1505 / 1278 | 2^6 | 2^13 |…
mention followup/deepmind-pairstack.md: …| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | 1-runs, separators 1..1, stride 1 | - | - | 9 | 7.2 |  |…
mention followup/frontier-window.md: …1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA). Halt derivable in both directions for windows of 16, 32 and 48 cells…
mention followup/write-only-test.md: …| 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA | leftward | 49 | 0.057 | 0.0000 (623) | alternating background with disordered defects |…
mention followup/contract-sat.md: …| 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA | left | none with up to 13 classes | none, same settings |…
mention followup/return-shape.md: …| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | 4 halts, 4 blow-ups, 2 other limits, 8 over time |…
mention followup/token-grammar.md: …| 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA | 141 | 13 | 128 |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
