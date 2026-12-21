# 1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB

summary: A twin of 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA: blocks of 1s with single holes, rounds of sweep and gliders that move a hole 3 cells at a time; the even rounds are the same and proved in Lean, the odd ones differ and can halt on a block of length 1. Accelerated run: no halt in 5.39e21 steps.
family field: hole-wandering solid block  group: G13
verdict: The question is open. Lean proves the whole round from an even first block and no halt in the first 107 steps. The machine halts exactly when F reads a 0; F is entered only from B reading a 1, and on the tapes seen that happens when a sweep that has passed an odd block meets a block of a single 1 (C&gt;1 0 1 0 runs into F on a 0). In 109 steps no round after step 2,136 started with a block shorter than 12 cells.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [kernel] The pieces of a round | [kernel] Rounds from an even first block | [kernel] Where the two machines part | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 5.39&middot;1021 steps (accelerated run, blocks of 2 and a back symbol) | [trusted] Every round starts on single holes | [trusted] The even rounds follow the formula | [heuristic] Growth shape: power/power | [heuristic] Why the width grows like t1/3 | [open] Does it halt from blank tape?
open claim: Not known. The even rounds are proved; odd first blocks make the sweep pass through holes, and the machine would halt if such a sweep met a block of a single 1. A proof needs the odd rounds as rules and an invariant that keeps blocks long.
explainer sections: ['twin', 'odd', 'growth', 'shape']

external: {"tracker": {"class": "Cubic Mess"}}
levgram: pass=False K=2 depth=10 compression=2.5 family=None depths=[0, 60, 140, 230, 215, 129, 107, 14, 10, 2, 2]
auto-sweep.tsv: {'log10_steps': '16.436', 'macro_steps': '8283000', 'schedule': '2b@0,2b:s@4051000,2b:as@5449000,2b:s@7267000', 'result': 'open', 'prev_deepest_claim_log10': '14.5'}
affine-sweep.tsv: {'K': '2b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '13.03', 'macro': '612000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '13.04', 'macro_2': '614000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '429056', 'log10steps': '7.25', 'candidate_proofs': '174', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2b', 'sample': 'edge', 'macro': '3902464', 'log10steps': '15.47', 'candidate_proofs': '743', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '2:10', 'right_seg': '1:0', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '15/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '1/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'blocklang: iid and markov block resamples never halt (unif 30%); robust: single and triple flips never halt'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '84400000', 'log10_steps_15s': '19.428', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.674', 'nonzeros': '5_436', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '3', 'out_of_time': '9', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '1', 'sweep_log10_30s': '14.73', 'w1_log10_5s': '13.52', 'w1_status': 'open', 'w2_log10_5s': '13.35', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"L": {"side": "L", "q": "E", "M": "", "E": "00", "D1": "11", "q2": "C", "M2": "", "F": "10", "D0": "10", "cnt": 489973, "nmax": 200}}, "family": "F10"}
mention EQUIVALENCES.md: …| F | `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE` | `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` | fail at 44 (AB) | 1 |…
mention FAMILIES.md: …| [`1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB`](1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB/README.md) | open | Cubic Mess | - | F10 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
