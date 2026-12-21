# 1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---

summary: Bouncer whose tape is a long list of counters (runs of a 3-cell word, separated by an extra 0); each sweep eats into the first counter and the far end of the list changes, like a queue; it halts only at A>0 0 1 1.
family field: two-sided bouncer, a queue of counters in the word 100  group: G08
verdict: The question is open. Lean proves the exact way a halt would happen (A&gt;0 0 1 1) and how the sweeps cross the counters; the C simulator finds no halt in the first 1011 steps. The rule that produces new counters at the end of the list has not been worked out.
claims: [kernel] The halting configurations | [kernel] How a halt comes about | [kernel] Crossing the counters | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 1011 steps | [trusted] What A sees when it reads 0 | [heuristic] A queue of counters | [heuristic] Growth shape | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. A proof would describe the queue: how a sweep pair acts on the first counter and on the end of the list, which new counters it appends, and why that never produces A&gt;0 0 1 1. Queue-like machines of this kind can behave like tag systems, which are hard in general. Window CTL up to 7 cells and n-gram CPS (widths up to 9, see the README for the larger runs) fail.
explainer sections: ['queue', 'moves', 'halt', 'shape', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=6 depth=63 compression=1.2 family=None depths=[0, 50, 113, 1465, 458, 364, 246, 187, 160, 70, 43, 63, 48, 34, 25, 21, 23, 10, 19, 16, 15, 15, 7, 13, 15, 12, 12, 9, 9, 14, 10, 10, 5, 12, 6, 11, 7, 7, 7, 6, 10, 4, 10, 13, 12, 7, 15, 9, 11, 9, 7, 11, 8, 7, 11, 7, 12, 5, 7, 15, 10, 6, 12, 6]
auto-sweep.tsv: {'log10_steps': '7.996', 'macro_steps': '3400000', 'schedule': '6@0,6b@2037000,12b@2754000,12b3@3282000', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.37', 'macro': '714000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.34', 'macro_2': '660000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '507904', 'log10steps': '5.71', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '13207552', 'log10steps': '7.42', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '505', 'N': '7650750', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '4/50', 'flip3': '10/50', 'unif': '50/50', 'iid': '50/50', 'markov': '34/50', 'lat1': '50/50', 'lat2': '41/50', 'lat3': '38/50', 'lat4': '23/50', 'lat5': '37/50', 'lat6': '42/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '51800000', 'log10_steps_15s': '9.296', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '42807', 'sec': '8.0', 'nonzeros': '1_253', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '6', 'out_of_time': '6', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.73', 'w1_log10_5s': '7.54', 'w1_status': 'open', 'w2_log10_5s': '7.46', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---, 1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---, 1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---
mention FAMILIES.md: …| [`1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---`](1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---/README.md) | open | Unknown | T18 (4) | F01 |  |…
mention followup/write-only-test.md: …| 1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA--- | left | 73,886 | 3,169 | 7.5 | 30 | A D E | 3,115 | 2,904 | 2,034 | fails |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
