# 1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---

summary: Has the transition table of 1RB0RC_1LC1LA with the states renamed, but starts differently, so it is a separate halting question: a bouncer over a periodic background (<code>001</code> / <code>111110</code>) carrying sparse drifting defects; no halt in any run. Accelerated run: no halt in 4.57e10 steps.
family field: bouncer with drifting defects  group: G09
verdict: The question is open. The machine is a bouncer over a periodic background that carries a growing number of defects; the sweeps over the background are proved in Lean for every length, but the defects move and interact in a way no closed description has been found for. No run has come near a halt: the halting state F is entered tens of millions of times per 109 steps and reads 0 every time; no halt in 1010 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] The sweep rules | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1010 steps | [trusted] No halt in the first 4.57&middot;1010 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] Growth shape: sqrt/sqrt | [heuristic] Background and defects | [heuristic] How the defects move | [heuristic] Right-end episodes | [trusted] The halting state is never close | [kernel] The same table as 1RB0RC_1LC1LA, a different start | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. A proof would have to control the defects: their kinds, speeds and what happens when they meet each other or an end. No closed language of the simple kinds found by the generic searches (windows of up to 11 cells, with run-length parity) contains the run.
explainer sections: ['what', 'rules', 'halt', 'try-law', 'shape', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=6 depth=63 compression=1.2 family=None depths=[0, 48, 111, 1390, 468, 408, 253, 195, 184, 91, 65, 60, 53, 40, 26, 27, 29, 20, 11, 18, 16, 16, 16, 10, 15, 8, 7, 10, 7, 13, 8, 8, 14, 9, 10, 10, 7, 12, 13, 10, 10, 14, 7, 4, 12, 11, 7, 14, 7, 9, 10, 7, 14, 9, 5, 6, 8, 9, 9, 12, 6, 4, 9, 9]
auto-sweep.tsv: {'log10_steps': '8.128', 'macro_steps': '3203000', 'schedule': '6b@0,6b:s@1251000,6b@2373000,12b@3092000', 'result': 'open', 'prev_deepest_claim_log10': '10.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.47', 'macro': '718000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.43', 'macro_2': '634000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '526336', 'log10steps': '5.72', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '13757440', 'log10steps': '7.44', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '6/50', 'iid': '4/50', 'markov': '0/50', 'lat1': '5/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,3,5 never halt (lat1 10%); robust: single and triple flips never halt'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '57200000', 'log10_steps_15s': '9.369', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '4.564', 'nonzeros': '2_146', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '3', 'out_of_time': '9', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.82', 'w1_log10_5s': '7.57', 'w1_status': 'open', 'w2_log10_5s': '7.57', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---, 1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---, 1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---
mention FAMILIES.md: …| [`1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---`](1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---/README.md) | open | Unknown | T18 (4) | F01 |  |…
mention followup/lap-carry-transducers.md: …| 1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---, 1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---, 1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD--- | carries grow from both ends: no |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
