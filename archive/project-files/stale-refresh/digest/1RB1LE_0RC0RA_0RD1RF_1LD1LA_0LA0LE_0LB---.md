# 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---

summary: Every sweep rewrites the tape between two codes: at the left end the numbers are long runs of 0s between short groups of 1s, at the right end they are long runs of 1s between short groups of 0s; the numbers look irregular. Accelerated run: no halt in 1.07e10 steps.
family field: list of numbers rewritten between two codes (runs of 0s and runs of 1s)  group: G10
verdict: The question is open. The tape is a list of numbers that each sweep translates between two codes: long runs of 0s (up to 52) between short groups like (10)^3 1 1 when the head is at the left end, long runs of 1s (up to 46) between 0 0 or 0 (01)^k when it is at the right end. Measured, not proved. Halting needs F on a 1, entered only from C on a 1; F has always found a 0.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.07&middot;1010 steps (accelerated run, blocks of 2 and a back symbol) | [heuristic] Growth shape: power/sqrt | [kernel] Shift rules of the sweeps | [heuristic] Two codes for one list | [heuristic] Never one step from a halt | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. The two forms are measured; the map a sweep makes on the list is not written down, and the list looks irregular, so this may be a chaotic machine.
explainer sections: ['codes', 'halt', 'shape']

external: {"tracker": {"class": "Spaghetti"}}
levgram: pass=False K=4 depth=63 compression=13.0 family=None depths=[0, 0, 64, 66, 2704, 658, 662, 661, 14, 15, 2, 1, 1, 15, 1, 1, 0, 0, 1, 1, 1, 330, 1, 1, 1, 0, 3, 0, 3, 1, 1, 1, 1, 0, 4, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]
auto-sweep.tsv: {'log10_steps': '8.141', 'macro_steps': '1838000', 'schedule': '8b3@0,10b3@737000,10b3:a@1384000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.93', 'macro': '576000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.90', 'macro_2': '536000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '5357568', 'log10steps': '6.76', 'candidate_proofs': '6521', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '9704448', 'log10steps': '7.53', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '510', 'N': '7803000', 'left_seg': '1:1', 'right_seg': '2:10', 'real': '0/1', 'flip1': '7/50', 'flip3': '18/50', 'unif': '50/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '50/50', 'lat2': '48/50', 'lat3': '46/50', 'lat4': '49/50', 'lat5': '33/50', 'lat6': '38/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '72800000', 'log10_steps_15s': '8.884', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '48860', 'sec': '8.001', 'nonzeros': '1_254', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.01', 'w1_log10_5s': '7.01', 'w1_status': 'open', 'w2_log10_5s': '7.16', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
mention FAMILIES.md: …| [`1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---`](1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/README.md) | open | Spaghetti | - | F11 |  |…
mention SPAGHETTI_CROSSINGS.md: …| `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | 1662 / 156057 / 150560 | 580 / 24092 / 18239 | 32 / 27 / 6 | 2^4 | 2^5 |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
