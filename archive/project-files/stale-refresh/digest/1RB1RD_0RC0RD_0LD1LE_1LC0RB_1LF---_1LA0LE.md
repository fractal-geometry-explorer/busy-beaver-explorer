# 1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE

summary: Decoded: a front halves blocks of 10 pairs with a binary cascade of resets (exact pass map, matches all simulated passes). Rare restarts replay the run from blank inside a buffer; a buffer 2 mod 3 halts. Model: one restart (merges) in 4.29e10 passes, ~1e32 steps. Accelerated run: no halt in 6.33e22 steps.
family field: two-block bouncer with a binary halving cascade and self-similar restarts  group: G10
verdict: Open, decoded. The tape is (10)x 0y; each pass a front halves the blocks of pairs, with a binary cascade of resets (README, "The pass map"). Rarely the pass ends in a restart: the machine replays its own run from blank inside a buffer of 0s, and the buffer mod 3 decides: 0 merges, 2 halts, 1 is not decoded yet. By the model the first restart (event 975,986, about 7&middot;1018 steps) merges, and there is no other in 4.29&middot;1010 passes (around 1032 steps).
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 6.33&middot;1022 steps (accelerated run, blocks of 4 and a back symbol) | [heuristic] Growth shape: power/sqrt | [kernel] The front's cycle, and k cycles at once | [trusted] The pass map agrees with the machine | [trusted] Halting tapes of the run's own shape | [heuristic] The run from blank by the model | [open] Does it halt from blank tape?
open claim: Not known. It halts if and only if (by the decoded rules) the run reaches a restart whose buffer is 2 mod 3; the nested case (buffer 1 mod 3) is not decoded yet.
explainer sections: ['structure', 'passmap', 'restarts', 'halting', 'shape']

external: {"tracker": {"class": "Cubic Mess"}}
levgram: pass=False K=2 depth=6 compression=7.8 family=None depths=[0, 0, 296, 111, 183, 0, 1]
auto-sweep.tsv: {'log10_steps': '17.662', 'macro_steps': '22828000', 'schedule': '2b2@0', 'result': 'open', 'prev_accel_log10': '22.802', 'prev_deepest_claim_log10': '22.8'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '11.62', 'macro': '424000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '11.50', 'macro_2': '386000', 'status_2': '-'}
order-splits.tsv: {'K': '2', 'back': '2', 'log10_steps_without': '16.84', 'log10_steps_with_order_splits': '17.31'}
drain-jumps.tsv: {'K': '2', 'back': '2', 'log10_steps_g_30s': '17.1', 'log10_steps_j_30s': '17.1', 'drain_jumps': '0', 'cycles_in_them': '0'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '133120', 'log10steps': '6.35', 'candidate_proofs': '20', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '4b', 'sample': 'edge', 'macro': '5634899', 'log10steps': '15.38', 'candidate_proofs': '367', 'verdict': 'open (false hit of the first version, see globcycle.md)'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '1:0', 'right_seg': '2:10', 'real': '0/1', 'flip1': '3/50', 'flip3': '9/50', 'unif': '50/50', 'iid': '1/50', 'markov': '4/50', 'lat1': '44/50', 'lat2': '27/50', 'lat3': '9/50', 'lat4': '5/50', 'lat5': '1/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 6 never halt (lat1 88%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '84600000', 'log10_steps_15s': '18.834', 'status_15s': 'open', 'K_240s': '4b', 'macro_240s': '1719800000', 'log10_steps_240s': '22.803', 'status_240s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.702', 'nonzeros': '1_267', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '3', 'out_of_time': '7', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '13.65', 'w1_log10_5s': '11.92', 'w1_status': 'open', 'w2_log10_5s': '12.20', 'w2_status': 'open'}
drain-jumps-runlengths.tsv: {'K': '2', 'back': '2', 'macro': '8700000', 'log10_steps': '17.1', 'order_jumps': '301195', 'back_to_back_runs': '145247', 'mean_run': '2.07', 'max_run': '16', 'share_of_macro_in_order_jumps': '0.035', 'share_in_runs_ge4': '0.369', 'runs_of_doubling_rules': '5665'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "B", "M": "", "E": "00", "D1": "11", "q2": "C", "M2": "", "F": "01", "D0": "01", "cnt": 6068, "nmax": 133}}, "family": "F10"}
mention FAMILIES.md: …| [`1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE`](1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE/README.md) | open | Cubic Mess | - | F10 |  |…
mention followup/globcycle.md: …`1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` (K = 4b) and `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` (K = 4b).…
mention followup/reprobe.md: …| `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` | 10^16.9 | 10^17.5 | 4b |…
mention followup/iterated-quick-sim.md: …| `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` | 10^17.55 (rleaccel_rec.py, K 4, back) | 10^22.80 (K 4, back) |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
