# 1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---

summary: A bouncer whose tape is a periodic background (<code>001</code> after a leftward sweep, <code>111110</code> after a rightward one) carrying sparse defects that drift at a few fixed speeds; it would halt only if a rightward sweep met two adjacent 1s at one phase, which no run has shown. Accelerated run: no halt in 4.39e10 steps.
family field: bouncer with drifting defects  group: G09
verdict: The question is open. The machine is a bouncer over a periodic background that carries a growing number of defects; the sweeps over the background are proved in Lean for every length, but the defects move and interact in a way no closed description has been found for. No run has come near a halt: the halting state F is entered tens of millions of times per 109 steps and reads 0 every time; no halt in 1010 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] The sweep rules | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1010 steps | [trusted] No halt in the first 4.39&middot;1010 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] Growth shape: sqrt/sqrt | [heuristic] Background and defects | [heuristic] How the defects move | [heuristic] Right-end episodes | [trusted] The halting state is never close | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. A proof would have to control the defects: their kinds, speeds and what happens when they meet each other or an end. No closed language of the simple kinds found by the generic searches (windows of up to 11 cells, with run-length parity) contains the run.
explainer sections: ['what', 'rules', 'halt', 'try-law', 'shape', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=6 depth=63 compression=1.2 family=None depths=[0, 52, 96, 1301, 447, 382, 252, 189, 161, 96, 48, 52, 41, 35, 21, 30, 18, 14, 28, 19, 22, 12, 14, 13, 7, 16, 13, 14, 13, 8, 12, 14, 12, 10, 17, 6, 11, 12, 10, 13, 6, 5, 12, 14, 6, 6, 6, 12, 4, 7, 9, 8, 11, 12, 11, 9, 11, 5, 4, 18, 15, 7, 7, 15]
auto-sweep.tsv: {'log10_steps': '8.123', 'macro_steps': '3274000', 'schedule': '6b@0,12b3@1353000,6b@1833000,6b:a@3102000', 'result': 'open', 'prev_deepest_claim_log10': '10.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.43', 'macro': '660000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.44', 'macro_2': '676000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '576512', 'log10steps': '5.76', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '13328384', 'log10steps': '7.43', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '509', 'N': '7772430', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '2/50', 'flip3': '8/50', 'unif': '50/50', 'iid': '50/50', 'markov': '43/50', 'lat1': '50/50', 'lat2': '46/50', 'lat3': '44/50', 'lat4': '31/50', 'lat5': '38/50', 'lat6': '39/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '67400000', 'log10_steps_15s': '9.427', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '4.796', 'nonzeros': '1_994', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '4', 'out_of_time': '8', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.73', 'w1_log10_5s': '7.49', 'w1_status': 'open', 'w2_log10_5s': '7.53', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---, 1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---, 1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---
mention FAMILIES.md: …| [`1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---`](1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---/README.md) | open | Unknown | T18 (4) | F01 |  |…
mention followup/lap-carry-transducers.md: …| 1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---, 1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---, 1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD--- | carries grow from both ends: no |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
