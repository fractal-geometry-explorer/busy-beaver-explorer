# 1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA

summary: A left bouncer over a 10 background carries a solid block of 1s that grows, splits and re-forms at irregular times (the staircase in the space-time diagram); the slow right end is a periodic 1111 0 1 0 1 0 pattern; open.
family field: bouncer with a wandering solid block  group: G10
verdict: The question is open. A left bouncer over a 10 background carries a solid block of 1s that grows, splits and re-forms at irregular times (the staircase in the space-time diagram); the slow right end is a periodic 1111 0 1 0 1 0 pattern; open. Lean proves no halt in the first 107 steps (the first 10,000 by the kernel alone), 10 shift rules of the sweeps; the rest of the description below is observation of the run, marked as such.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 9.85·10277 steps (accelerated run) | [heuristic] Growth shape: power/sqrt | [kernel] 10 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer with a wandering solid block | [kernel] 10 shift rules of the sweeps | [trusted] Where a halt can happen (closed tape language, 5-cell windows) | [heuristic] Macro structure: bouncer with a wandering solid block | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. F reading 0 halts. The 5-cell closed language allows this only with 00010 to the right of the head.
explainer sections: ['structure', 'halting', 'proved', 'later', 'shape', 'related-machines']

external: {"tracker": {"class": "Quadratic Mess"}}
levgram: pass=False K=6 depth=62 compression=799.9 family=None depths=[0, 322881, 211839, 18, 2, 2, 4, 2, 1, 2, 4, 3, 2, 3, 2, 3, 2, 1, 1, 1, 2, 2, 3, 3, 2, 1, 0, 1, 2, 2, 3, 0, 1, 3, 2, 0, 0, 2, 0, 0, 2, 1, 1, 1, 3, 2, 2, 1, 0, 1, 1, 2, 1, 1, 1, 3, 4, 1, 0, 1, 1, 1, 4]
auto-sweep.tsv: {'log10_steps': '154.05', 'macro_steps': '23781000', 'schedule': '4b3@0,4b2@3544000', 'result': 'open', 'prev_deepest_claim_log10': '278.0'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '19.25', 'macro': '1158000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '19.25', 'macro_2': '1130000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14667776', 'log10steps': '7.17', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '15080448', 'log10steps': '10.85', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '2:10', 'right_seg': '2:10', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '50/50', 'iid': '25/50', 'markov': '0/50', 'lat1': '25/50', 'lat2': '4/50', 'lat3': '24/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '1/50', 'raw_signals': 'lattice: defects on lattice mod 4,5 never halt (lat1 50%); order: markov never halts but iid does (50%); robust: single and triple flips never halt'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4', 'macro_15s': '2312397', 'log10_steps_15s': '37.464', 'status_15s': 'overflow'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '7.202', 'nonzeros': '402_227', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '6', 'out_of_time': '4', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '19.25', 'w1_log10_5s': '19.25', 'w1_status': 'open', 'w2_log10_5s': '19.25', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
related same_table: 1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE
mention FAMILIES.md: …| [`1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`](1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA/README.md) | open | Quadratic Mess | T81 (2) | F10 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
