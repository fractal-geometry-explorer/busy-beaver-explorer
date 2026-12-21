# 1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA

summary: The tape is a chain of long solid blocks separated by single 0s, with an alternating tail; the last block is halved over and over, each half moving into the block before it, and the chain is rebuilt when it runs out.
family field: chain of solid blocks, the last one halved again and again  group: G13
verdict: The question is open. Lean proves no halt in the first 10,000 steps by the kernel alone and in the first 107 with native_decide; the C simulator finds no halt in the first 109 steps; an exact macro simulator (blocks of 2 cells) finds no halt in the first 1015 steps. Lean proves that this machine halts from blank tape if and only if 1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA does (F10.halts_iff): both reduce to the same map on lists of block lengths, so the two holdouts are one open question, and halting of both is reduced in Lean to a question about that map.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 3.99·1023 steps (accelerated run) | [heuristic] Growth shape: power/power | [trusted] No halt in the first 1015 steps | [heuristic] A chain of blocks, the last one halved | [trusted] The halting state, seen from the run | [kernel] Halts if and only if 1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA halts | [trusted] The common map: no stop in 20,000 records | [open] Does it halt from blank tape?
open claim: Not known.
explainer sections: ['layers', 'structure', 'halting', 'shape']

external: {"tracker": {"class": "Cubic Mess"}, "deepmind": {"kind": "acceleration", "path": "Accelerations/M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA.lean", "how": "Stacked"}}
levgram: pass=False K=2 depth=31 compression=2.4 family=None depths=[0, 0, 1, 524, 695, 1546, 1523, 914, 845, 468, 444, 283, 236, 166, 110, 103, 41, 35, 27, 14, 4, 11, 0, 5, 1, 1, 0, 0, 0, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '13.764', 'macro_steps': '5050000', 'schedule': '2@0,2:a@2345000,2@3371000,2b3@4263000', 'result': 'open', 'prev_deepest_claim_log10': '23.6'}
affine-sweep.tsv: {'K': '2b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '11.02', 'macro': '620000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '10.92', 'macro_2': '576000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '11719680', 'log10steps': '10.18', 'candidate_proofs': '532', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '2831360', 'log10steps': '13.09', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '2:01', 'real': '0/1', 'flip1': '6/50', 'flip3': '3/50', 'unif': '5/50', 'iid': '1/50', 'markov': '5/50', 'lat1': '5/50', 'lat2': '1/50', 'lat3': '0/50', 'lat4': '4/50', 'lat5': '0/50', 'lat6': '3/50', 'raw_signals': 'lattice: defects on lattice mod 3,5 never halt (lat1 10%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2', 'macro_15s': '63200000', 'log10_steps_15s': '17.047', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.981', 'nonzeros': '1_310', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '1', 'sweep_log10_30s': '12.43', 'w1_log10_5s': '11.24', 'w1_status': 'open', 'w2_log10_5s': '11.15', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
mention REDUCED_EQUIVALENCE_SCREEN.md: …| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` and `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` | F10 (block-splitting mess) | X is Y with every block of ones doubled: at every right turn, X's list of 1-runs is exactly twice Y's (1^2 for 1^1, 1^234 for 1^117, ...). X takes about 6 times as many steps. | List of 1-runs compared at every right turn: 473 of 474 agree (all but the first), through 1.2·10^…
mention EQUIVALENCES.md: …from blank tape if and only if `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` does (`F10.halts_iff`, kernel only, in…
mention FAMILIES.md: …| [`1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA`](1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA/README.md) | open | Cubic Mess | - | F10 | DeepMind: acceleration |…
commit 2026-12-05 F10 doubled pair: explainers in four layers, from raw tape to the common map (#824)
commit 2026-12-04 F10 doubled pair: prove in Lean that the two halt together (#804)
commit 2026-12-04 Equivalence screen at the level of reduced systems: four new relations among open holdouts (#774)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
