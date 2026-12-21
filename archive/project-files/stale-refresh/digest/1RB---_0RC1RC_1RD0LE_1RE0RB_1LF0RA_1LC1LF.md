# 1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF

summary: Bouncer: the right end gains 3 cells per sweep; the tape is long runs of the word 0111 separated by short junctions and solid runs of 1s, which are rewritten each time the head reaches the slowly growing left end (no regular pattern found). Accelerated run: no halt in 5.91e14 steps.
family field: bouncer over 0111 blocks with a slowly consumed left side (chaotic)  group: G10
verdict: Open. The right side is a regular bouncer (3 new cells per sweep); the left side is a sequence of blocks (0111)n and 1k that the sweeps rewrite irregularly. No macro rule has been found.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 5.91&middot;1014 steps (accelerated run, best mode) | [heuristic] Growth shape: power/sqrt | [heuristic] The structure of the run | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. No closed rule set has been found; see the README for what a proof would need.
explainer sections: ['structure', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=8 depth=28 compression=5.9 family=None depths=[0, 0, 13, 9, 17, 33, 36, 969, 553, 42, 69, 490, 230, 174, 358, 98, 216, 42, 44, 29, 35, 94, 70, 43, 7, 3, 8, 2, 2]
auto-sweep.tsv: {'log10_steps': '14.772', 'macro_steps': '14754000', 'schedule': '8b@0,8b:s@5672000,8b:as@8581000,8b3@13564000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.47', 'macro': '1252000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.48', 'macro_2': '1306000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '603136', 'log10steps': '5.99', 'candidate_proofs': '1099', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '8b', 'sample': 'edge', 'macro': '3075072', 'log10steps': '13.12', 'candidate_proofs': '2774', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '1:1', 'right_seg': '4:1101', 'real': '0/1', 'flip1': '11/50', 'flip3': '31/50', 'unif': '50/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '0/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'blocklang: iid and markov block resamples never halt (unif 100%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '178200000', 'log10_steps_15s': '9.607', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.951', 'nonzeros': '17_804', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '4', 'out_of_time': '8', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '8.07', 'w1_log10_5s': '7.64', 'w1_status': 'open', 'w2_log10_5s': '7.66', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "two counters, head bouncing between them", "best": {"L": {"side": "L", "q": "F", "M": "", "E": "00", "D1": "11", "q2": "B", "M2": "", "F": "10", "D0": "01", "cnt": 155791, "nmax": 44}, "R": {"side": "R", "q": "B", "M": "", "E": "10", "D1": "1111", "q2": "F", "M2": "", "F": "01", "D0": "1101
related same_table: 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---, 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---
mention FAMILIES.md: …| [`1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF`](1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF/README.md) | open | Unknown | T27 (3) | F11 |  |…
mention followup/write-only-test.md: …| 1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF | rightward | 9 | 0.249 | 0.0003 (469) | bouncer over 0111 blocks (chaotic) |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
