# 1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---

summary: A conveyor: a counter-like engine at the left end writes words that ride right 9 cells per round trip, and the right end eats them, shortening the last run by 2 words per round trip. Accelerated run: no halt in 5.11e10 steps.
family field: conveyor between a left engine and a right-end reader  group: G09
verdict: The question is open. At a right turn the tape is a word over 100, 10 and 10000 (at a left turn: blocks of 5 and 7 ones and the group 2 6 9). All of it except a zone at the left end slides 9 cells to the right per round trip; the right end consumes the last run of 100s, two per round trip. The left zone acts like a counter: usually a few hundred cells, it sometimes reaches thousands (carries). The sweep rules are proved in Lean. Lean proves no halt in the first 107 steps (10,000 by the kernel alone); the C simulator finds none in 109.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 5.11&middot;1010 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] Growth shape: sqrt/sqrt | [kernel] The sweep rules | [heuristic] A conveyor | [heuristic] The left engine | [heuristic] The reader at the right end | [trusted] The halt needs 1 D&gt;1 | [kernel] The mirrored table of 1RB0RC_1LC1LA, a different start | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The right-end reader looks like a simple finite process on the runs it eats; the left engine is a counter-like zone whose output is not understood. A proof would describe both and show that the reader never meets a word that halts.
explainer sections: ['shape', 'structure', 'sweeps', 'halting', 'try-law', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=6 depth=63 compression=1.2 family=None depths=[0, 61, 94, 1451, 402, 352, 240, 154, 156, 76, 52, 57, 44, 25, 33, 18, 24, 14, 18, 15, 24, 14, 12, 10, 12, 3, 6, 8, 8, 5, 5, 3, 10, 7, 8, 5, 8, 8, 8, 7, 8, 10, 6, 6, 8, 14, 8, 9, 7, 6, 6, 4, 10, 8, 13, 10, 6, 7, 6, 12, 7, 4, 6, 8]
auto-sweep.tsv: {'log10_steps': '8.042', 'macro_steps': '2888000', 'schedule': '6b2@0,6b2:s@1196000,12b@2102000,6b2@2684000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.30', 'macro': '634000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.29', 'macro_2': '610000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '495616', 'log10steps': '5.7', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '10166272', 'log10steps': '7.31', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '504', 'N': '7620480', 'left_seg': '3:010', 'right_seg': '1:1', 'real': '0/1', 'flip1': '1/50', 'flip3': '0/50', 'unif': '26/50', 'iid': '6/50', 'markov': '0/50', 'lat1': '5/50', 'lat2': '2/50', 'lat3': '2/50', 'lat4': '3/50', 'lat5': '3/50', 'lat6': '1/50', 'raw_signals': 'order: markov never halts but iid does (12%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '62000000', 'log10_steps_15s': '9.353', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '4.801', 'nonzeros': '1_363', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '4', 'out_of_time': '8', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.82', 'w1_log10_5s': '7.44', 'w1_status': 'open', 'w2_log10_5s': '7.45', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---, 1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---, 1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---
mention FAMILIES.md: …| [`1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---`](1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---/README.md) | open | Unknown | T18 (4) | F01 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
