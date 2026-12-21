# 1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---

summary: A block of ones grows at the left end and is periodically frozen into a new domain of 10s; the tape is a growing list of periodic domains with stationary walls, and the slow right end grows by one cell at rare events; halting needs F reading 1. Accelerated run: no halt in 6.38e10 steps.
family field: Domain builder: a block of ones at the fast end frozen into ever longer domains  group: G01
verdict: The question is open. The tape is a sequence of domains, each a periodic pattern (mostly built from 10, 0111 and blocks of 1s), separated by walls that barely move. At the left end a block of 1s grows by about two cells per visit of the head until it is frozen into a domain of 10s, and a new block starts. The right end grows by one cell at rare events (62 in 3&middot;109 steps). No macro map is known.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 6.38&middot;1010 steps (accelerated run, blocks of 4 and a back symbol) | [kernel] Sweeps over 10s | [trusted] Rare events at the right end | [heuristic] Domains with frozen walls | [heuristic] Growth shape: exp/sqrt | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. Next step: Find what freezes the left block (a signal from the right end?), the sequence of block lengths, and the rewriting rules of the domains; then accelerate by domain events.
explainer sections: ['domains', 'shape']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=8 depth=63 compression=1.8 family=None depths=[0, 0, 1, 1, 2, 10, 81, 374, 190, 118, 271, 96, 65, 25, 135, 139, 9, 4, 7, 53, 3, 7, 3, 4, 2, 10, 18, 6, 3, 5, 44, 5, 2, 7, 6, 5, 5, 9, 4, 5, 3, 3, 7, 7, 3, 3, 5, 4, 3, 4, 4, 4, 4, 2, 7, 6, 3, 2, 11, 5, 4, 2, 2, 7]
auto-sweep.tsv: {'log10_steps': '9.207', 'macro_steps': '17042000', 'schedule': '8b3@0,8b@6002000,8b2@9535000,8b@12961000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.37', 'macro': '982000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.44', 'macro_2': '1150000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '489472', 'log10steps': '5.69', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '11579392', 'log10steps': '7.51', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '2:10', 'right_seg': '1:1', 'real': '0/1', 'flip1': '16/50', 'flip3': '24/50', 'unif': '50/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '50/50', 'lat2': '34/50', 'lat3': '48/50', 'lat4': '36/50', 'lat5': '47/50', 'lat6': '40/50', 'raw_signals': 'gaps: seg 1 (p=1 sea 1): 98% of 81 defect gaps divisible by 2'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '3338', 'carries': '105', 'longest_carry': '20', 'letters': '127', 'four_grams': '319', 'out_conflicts_r0': '23', 'out_conflicts_r16': '27', 'in_conflicts_r0': '14', 'in_conflicts_r16': '3'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '145800000', 'log10_steps_15s': '9.557', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '7.89', 'nonzeros': '1_630', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.97', 'w1_log10_5s': '7.57', 'w1_status': 'open', 'w2_log10_5s': '7.56', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "B", "M": "", "E": "0", "D1": "01", "q2": "C", "M2": "", "F": "0", "D0": "11", "cnt": 258838, "nmax": 13}}, "family": "F11"}
mention FAMILIES.md: …| [`1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---`](1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/README.md) | open | Unknown | - | F11 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
