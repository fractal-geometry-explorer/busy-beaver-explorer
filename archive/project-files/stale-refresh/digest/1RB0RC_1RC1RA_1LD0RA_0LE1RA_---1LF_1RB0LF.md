# 1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF

summary: A bouncer whose tape is three parts: a left end that cycles through about ten prefixes, a middle of identical blocks 1010^8 that gains one block per cycle, and a right end of runs of 110 and 10 that changes irregularly; the machine halts as soon as C crosses an even run of 1s followed by a 0, which Lean proves. Accelerated run: no halt in 3.94e10 steps.
family field: Bouncer with a periodic middle and an irregular right end  group: G02
verdict: The question is open. The head sweeps between the ends and each sweep adds about one cell at an end, so time is about quadratic in the width. Lean proves the shift rules and that C meeting 1^(2n+2) 0 halts at once; the run has never met it in 1010 steps, but the right end is not decoded.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] Halting family | [kernel] Shift rules, for every length | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/sqrt | [trusted] No halt in 1010 steps | [trusted] No halt in the first 3.94&middot;1010 steps (accelerated run, blocks of 6 and a back symbol) | [trusted] No closed tape language from windows up to 7 | [heuristic] Three parts of the tape | [open] Does it halt? | [trusted] Related holdouts
open claim: Not known. What is left is the right end: whether a sweep ever brings C onto an even run of 1s followed by a 0 (or another E-on-0 pattern).
explainer sections: ['tape', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Bouncer + Chaotic Edge"}}
levgram: pass=False K=1 depth=56 compression=7.7 family=None depths=[0, 1, 21, 17, 3830, 3827, 1914, 956, 1, 0, 0, 1, 0, 0, 0, 955, 3, 956, 1, 0, 1, 0, 0, 0, 955, 954, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.873', 'macro_steps': '20856000', 'schedule': '8b@0,12b2@5913000,12b2:s@10170000,12b2@14508000,12b2:a@18569000', 'result': 'open', 'prev_deepest_claim_log10': '10.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.45', 'macro': '1572000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.45', 'macro_2': '1542000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '548864', 'log10steps': '5.82', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '11472896', 'log10steps': '7.47', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '507', 'N': '7711470', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '6/50', 'flip3': '10/50', 'unif': '50/50', 'iid': '39/50', 'markov': '27/50', 'lat1': '41/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,3,5 never halt (lat1 82%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '142400000', 'log10_steps_15s': '9.412', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '25218', 'sec': '8.013', 'nonzeros': '237', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '9', 'out_of_time': '3', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.99', 'w1_log10_5s': '7.55', 'w1_status': 'open', 'w2_log10_5s': '7.59', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
related same_table: 1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF
mention FAMILIES.md: …| [`1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF`](1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/README.md) | open | Bouncer + Chaotic Edge | T106 (2) | F08 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
