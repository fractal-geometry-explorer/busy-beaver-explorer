# 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---

summary: The tape is an alternating stretch 1 0 1 0 … with one or two extra 1s (markers) in it; the markers move so that the stretch is cut in halves, thirds and back to one piece. Width ~ t^(1/3). Accelerated run: no halt in 1.09e22 steps.
family field: alternating stretch cut by marker 1s  group: G13
verdict: The question is open. Lean proves no halt in the first 107 steps; the C simulator shows none in 109. How the markers move is not yet understood.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.09&middot;1022 steps (accelerated run, blocks of 2 and a back symbol) | [trusted] Tape shape | [heuristic] Growth shape: power/power | [heuristic] Growth like t1/3 | [heuristic] How it could halt | [open] Does it halt from blank tape?
open claim: Not known. The stretch keeps its alternating shape in every case printed; how the markers move, and why B never reads a 1 next to a 1, are open.
explainer sections: ['markers', 'growth', 'shape']

external: {"tracker": {"class": "Cubic Mess"}, "dm_stack": {"pr": 57, "commit": "477ddee", "date": "2 December 2026", "path": "Accelerations/StackReduction/M_1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LAHHH.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LAHHH.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "6956fc5", "date": "4 December 2026", "identical": true}}}
levgram: pass=False K=2 depth=9 compression=116.6 family=None depths=[0, 187, 277, 22094, 337, 146, 142, 17, 0, 5]
auto-sweep.tsv: {'log10_steps': '17.847', 'macro_steps': '17972000', 'schedule': '2b2@0', 'result': 'open', 'prev_deepest_claim_log10': '14.4'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '12.46', 'macro': '524000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '12.65', 'macro_2': '604000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '537600', 'log10steps': '5.73', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2b2', 'sample': 'edge', 'macro': '6678528', 'log10steps': '16.56', 'candidate_proofs': '1453', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '2:01', 'right_seg': '2:01', 'real': '0/1', 'flip1': '10/50', 'flip3': '26/50', 'unif': '50/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '20/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,3,5 never halt (lat1 40%); blocklang: iid and markov block resamples never halt (unif 100%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '100400000', 'log10_steps_15s': '20.071', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.943', 'nonzeros': '5_793', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '13.80', 'w1_log10_5s': '12.66', 'w1_status': 'open', 'w2_log10_5s': '13.52', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
mention FAMILIES.md: …| [`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`](1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---/README.md) | open | Cubic Mess | - | F10 |  |…
mention followup/deepmind-pairstack.md: …| `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` | 1-runs, separators 1..1, stride 1 | - | - | 17.847 | 8.9 |  |…
mention followup/globcycle.md: …`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` (K = 2b2). There every length grows linearly for a while, for example…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
