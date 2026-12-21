# 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC

summary: A queue: the tape is a row of blocks of ones separated by 0 0 1 0 0; at each visit of the left end the first block is taken apart and paid out, every other block gains 6 ones, and new small blocks are made at the right end (69,068 checks, no exception), so blocks age through the queue like the words of a tag system.
family field: queue of growing blocks (tag-system-like)  group: G09
verdict: The question is open. The tape is a first-in first-out queue of blocks of ones; the law by which blocks move through the queue is checked in simulation at every visit of the first 3&middot;109 steps, and the sweep moves are proved in Lean (kernel). How the new blocks at the right end are formed from the removed one is not yet worked out.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 5.66·1012 steps (accelerated run) | [heuristic] Growth shape: sqrt/sqrt | [kernel] Sweep moves | [trusted] The queue law | [heuristic] Queue length | [open] Does it halt from blank tape?
open claim: Not known. The queue law is measured; the rule that turns the removed front block into new blocks at the back, which is what a proof (or a halt) would hinge on, is not known yet.
explainer sections: ['shape', 'queue']

external: {"tracker": {"class": "Cubic Mess"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC.lean", "build_failed": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0"}}}
levgram: pass=False K=2 depth=63 compression=1.1 family=None depths=[0, 0, 2, 3, 2, 6, 1, 2, 1, 5, 1, 1, 4, 2, 3, 3, 1, 6, 3, 6, 8, 5, 9, 4, 6, 7, 2, 10, 6, 9, 6, 5, 8, 13, 5, 9, 8, 12, 5, 10, 11, 12, 17, 9, 13, 16, 9, 15, 16, 8, 13, 22, 13, 14, 22, 16, 18, 19, 4, 17, 16, 15, 7, 18]
auto-sweep.tsv: {'log10_steps': '9.107', 'macro_steps': '20045000', 'schedule': '2b@0,2b:s@9764000,2b:os@13758000,2b:s@17521000', 'result': 'open', 'prev_deepest_claim_log10': '12.8'}
affine-sweep.tsv: {'K': '2b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.62', 'macro': '1294000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.52', 'macro_2': '1076000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '909312', 'log10steps': '5.96', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '8620032', 'log10steps': '8.37', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '2/50', 'flip3': '4/50', 'unif': '18/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '0/50', 'lat2': '26/50', 'lat3': '0/50', 'lat4': '15/50', 'lat5': '0/50', 'lat6': '5/50', 'raw_signals': 'blocklang: iid and markov block resamples never halt (unif 36%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '157600000', 'log10_steps_15s': '10.227', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.825', 'nonzeros': '254', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '8', 'out_of_time': '4', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '1', 'sweep_log10_30s': '8.38', 'w1_log10_5s': '7.81', 'w1_status': 'open', 'w2_log10_5s': '7.72', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"L": {"side": "L", "q": "E", "M": "", "E": "0", "D1": "01", "q2": "A", "M2": "", "F": "0", "D0": "11", "cnt": 7851, "nmax": 54}}, "family": "F10"}
mention FAMILIES.md: …| [`1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`](1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/README.md) | open | Cubic Mess | - | F10 |  |…
mention LEADS-50(5 Dec): …| 48 | 1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA, 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE, 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC | Diagnose why DeepMind's PR 68 files for these fail to build at the PR head, and draft a short note the user can post. | Gets three more reductions merged upstream for later use; posting is the user's call. | S |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
