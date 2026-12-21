# 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD

summary: The right side grows like a counter in base 3/2 (each new cell 1.5 times the visits of the last), the left side slowly; it halts only if B reads a 1 (family H, Collatz-like candidate).
family field: G11-H base 3/2 (1RB0LA_0RC---)  group: G11
verdict: The question is open. The right side of the tape behaves like a counter in base 3/2, the numeration of Collatz-like machines; the machine halts only if state B reads a 1. No halt in the first 1011 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] The sweeps of the run | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1011 steps | [trusted] Right extensions by factors of 1.5 | [heuristic] Growth shape: exp/exp | [heuristic] A base-3/2 counter | [open] Does it halt from blank tape? | [trusted] Exactly 2/3 as many visits every 3 cells
open claim: Not known. It halts only if B reads a 1 (after A0 or E1); the right side looks like a base-3/2 counter, whose rules are not decoded.
explainer sections: ['base32', 'right', 'left', 'halt', 'open', 'shape']

external: {"tracker": {"class": "Shift-overflow counter"}}
levgram: pass=False K=1 depth=56 compression=2.6 family=None depths=[0, 185, 60, 14, 62, 1, 3, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 3, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 0, 1, 1, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.216', 'macro_steps': '2235000', 'schedule': '8b2@0,12b@821000', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.23', 'macro': '560000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.15', 'macro_2': '468000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '617472', 'log10steps': '5.86', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '4663296', 'log10steps': '6.99', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '240', 'N': '2000000', 'left_seg': '1:0', 'right_seg': '1:0', 'real': '0/1', 'flip1': '4/50', 'flip3': '14/50', 'unif': '50/50', 'iid': '49/50', 'markov': '30/50', 'lat1': '33/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,3,5 never halt (lat1 66%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '26200000', 'log10_steps_15s': '8.910', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.664', 'nonzeros': '73', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.29', 'w1_log10_5s': '7.34', 'w1_status': 'open', 'w2_log10_5s': '7.46', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "D", "M": "", "E": "001", "D1": "101", "q2": "A", "M2": "", "F": "100", "D0": "100", "cnt": 134745, "nmax": 7}}, "family": "F02"}
mention FAMILIES.md: …| [`1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD`](1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD/README.md) | open | Shift-overflow counter | - | F02 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
