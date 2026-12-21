# 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB

summary: A bouncer whose tape, after a rightward sweep, is a sequence of pairs 1^a 0 (01)^b; the leftward sweep turns each (01)^b into a block of 2b ones, so the two numbers of a pair trade places every round trip, and the list evolves like a cellular automaton; halting needs B to land on two 0s from the right, never seen.
family field: bouncer over a list of number pairs  group: G09
verdict: The question is open. The tape is a list of pairs of numbers written as 1^a 0 (01)^b; the sweep rules over the pieces are proved in Lean, but the evolution of the list has no known rule. No halt in 1010 steps.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] The sweep rules | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1010 steps | [heuristic] Growth shape: sqrt/sqrt | [heuristic] Pairs 1^a 0 (01)^b | [trusted] The halting state is never close | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. The pieces are crossed by proved rules, but how a round trip rewrites the list of pairs (a, b) is not understood; a proof needs an invariant of the list that keeps two 0s away from where E or F turn left.
explainer sections: ['what', 'rules', 'halt', 'shape']

external: {"tracker": {"class": "Chaotic 1dCA-like in bouncer"}, "deepmind": {"kind": "acceleration", "path": "Accelerations/M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB.lean", "how": "Transducer"}}
levgram: pass=False K=1 depth=62 compression=1.6 family=None depths=[0, 1478, 0, 1, 1, 1368, 0, 1, 3, 2, 1, 1, 2, 54, 2, 178, 0, 24, 60, 111, 16, 14, 33, 35, 9, 2, 27, 28, 9, 2, 10, 19, 33, 2, 12, 7, 19, 4, 11, 5, 13, 0, 13, 2, 8, 1, 10, 3, 11, 3, 9, 1, 16, 1, 9, 3, 6, 0, 8, 1, 11, 0, 14]
auto-sweep.tsv: {'log10_steps': '7.999', 'macro_steps': '1819000', 'schedule': '8b3@0,10b2@1721000', 'result': 'open', 'prev_deepest_claim_log10': '10.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.82', 'macro': '376000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.93', 'macro_2': '486000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '581632', 'log10steps': '5.76', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '1043456', 'log10steps': '6.67', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:0', 'right_seg': '1:1', 'real': '0/1', 'flip1': '3/50', 'flip3': '4/50', 'unif': '48/50', 'iid': '29/50', 'markov': '35/50', 'lat1': '45/50', 'lat2': '17/50', 'lat3': '44/50', 'lat4': '12/50', 'lat5': '15/50', 'lat6': '11/50', 'raw_signals': 'gaps: seg 1 (p=1 sea 1): 100% of 77 defect gaps divisible by 2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '42200000', 'log10_steps_15s': '8.698', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '5.16', 'nonzeros': '715', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.17', 'w1_log10_5s': '7.16', 'w1_status': 'open', 'w2_log10_5s': '7.29', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
mention FAMILIES.md: …| [`1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`](1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB/README.md) | open | Chaotic 1dCA-like in bouncer | - | F11 | DeepMind: acceleration |…
mention followup/write-only-test.md: …| 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB | left | 29,676 | 3,302 | 18.4 | 70 | B D | 1,376 | 1,247 | 13 | fails |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
