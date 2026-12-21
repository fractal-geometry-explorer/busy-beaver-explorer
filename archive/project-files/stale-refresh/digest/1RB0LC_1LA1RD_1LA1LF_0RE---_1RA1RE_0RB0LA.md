# 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA

summary: Bouncer over runs of 01 separated by single 0s (run lengths mostly 3, 5, 8, 11); at the left end an 11-cell word 01010010101 repeats up to a few hundred times, grows, and is then eaten back, again and again, while the rest of the tape changes irregularly. No regime proved. Accelerated run: no halt in 1.72e10 steps.
family field: bouncer over runs of 01 with a growing and shrinking end block  group: G08
verdict: The question is open. Lean proves the halting configurations and no halt in the first 107 steps. The structure below is observed in simulations, not proved. No halt in the first 109 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.72&middot;1010 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] Growth shape: sqrt/sqrt | [trusted] B never reads 1 with a 1 to its right (so far) | [heuristic] Runs of 01 and a breathing end block | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The end block's growth and decay look regular, but between two such cycles the tape is rewritten irregularly, and the run lengths that come out of each cycle have not been predicted. A proof would need either a rule for the whole cycle in terms of the run lengths or an invariant language for runs of 01 (which window-CTL with K &le; 7 did not find).
explainer sections: ['halt', 'runs', 'shape', 'related-machines']

external: {"tracker": {"class": "Unknown"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA1RD_1LA1LF_0REHHH_1RA1RE_0RB0LA.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RB0LC_1LA1RD_1LA1LF_0REHHH_1RA1RE_0RB0LA.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=False K=1 depth=61 compression=1.3 family=None depths=[0, 0, 517, 1, 368, 516, 0, 1696, 82, 3, 1, 9, 42, 0, 0, 42, 9, 1, 0, 1, 6, 1, 0, 3, 3, 0, 0, 4, 2, 4, 0, 0, 0, 1, 1, 3, 0, 4, 1, 0, 1, 26, 2, 27, 0, 2, 2, 3, 0, 2, 1, 4, 1, 2, 3, 3, 1, 3, 0, 0, 1, 2]
auto-sweep.tsv: {'log10_steps': '8.078', 'macro_steps': '5580000', 'schedule': '8b3@0,10b2@1577000,12b@5415000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.96', 'macro': '804000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.95', 'macro_2': '788000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '12138496', 'log10steps': '7.09', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '9904128', 'log10steps': '7.4', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '6/50', 'flip3': '15/50', 'unif': '50/50', 'iid': '50/50', 'markov': '22/50', 'lat1': '50/50', 'lat2': '18/50', 'lat3': '25/50', 'lat4': '18/50', 'lat5': '7/50', 'lat6': '13/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '82800000', 'log10_steps_15s': '8.963', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '38750', 'sec': '8.001', 'nonzeros': '917', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '9', 'out_of_time': '2', 'hung': '1', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.43', 'w1_log10_5s': '7.05', 'w1_status': 'open', 'w2_log10_5s': '7.15', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB
mention FAMILIES.md: …| [`1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA`](1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA/README.md) | open | Unknown | T75 (2) | F01 |  |…
mention followup/write-only-test.md: …| 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA | left | 55,260 | 7,112 | 5.1 | 96 | A C F | 2 | 0 | 0 | passes: plain sweeps |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
