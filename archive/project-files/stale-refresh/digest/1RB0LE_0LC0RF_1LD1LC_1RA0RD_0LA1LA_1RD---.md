# 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---

summary: Bouncer over an irregular tape of short 1-runs; it halts only if D, moving right, reads 0 0 1 1, and in 2*10^9 steps the cells after D's 0 have never been 0 1 1.
family field: chaotic two-sided bouncer, short runs  group: G08
verdict: The question is open. Lean proves the exact way a halt would happen (D&gt;0 0 1 1, D moving right) and that the other way in is harmless; the C simulator finds no halt in the first 1011 steps, and the halting pattern never comes close to appearing. No invariant that excludes it is known.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] How a halt comes about | [kernel] The way in through E is harmless | [kernel] Shift rules | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 1011 steps | [trusted] What D sees when it reads 0 | [heuristic] No regular words | [heuristic] Growth shape | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. A proof would have to show that D, moving right, never reads a 0 followed by 0 1 1. The tape looks irregular and no invariant for it is known. Window CTL up to 7 cells and n-gram CPS (widths up to 9, see the README for the larger runs) fail.
explainer sections: ['moves', 'halt', 'shape']

external: {"tracker": {"class": "Spaghetti"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=False K=4 depth=63 compression=2.6 family=None depths=[0, 1, 15, 536, 188, 140, 95, 837, 835, 819, 28, 796, 417, 412, 17, 15, 212, 17, 22, 16, 15, 16, 12, 11, 17, 17, 15, 15, 8, 11, 17, 11, 12, 103, 11, 105, 9, 10, 10, 9, 11, 8, 7, 11, 10, 9, 98, 8, 3, 52, 57, 153, 6, 6, 58, 8, 56, 62, 3, 51, 11, 3, 52, 6]
auto-sweep.tsv: {'log10_steps': '8.238', 'macro_steps': '2011000', 'schedule': '8b3@0,12b2@727000,12b2:s@1340000,12b2@1875000', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.99', 'macro': '506000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.97', 'macro_2': '486000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '11292672', 'log10steps': '7.07', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '10715136', 'log10steps': '7.34', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '4:0100', 'real': '0/1', 'flip1': '7/50', 'flip3': '18/50', 'unif': '50/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '2/50', 'lat2': '0/50', 'lat3': '2/50', 'lat4': '0/50', 'lat5': '1/50', 'lat6': '0/50', 'raw_signals': 'blocklang: iid and markov block resamples never halt (unif 100%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '31400000', 'log10_steps_15s': '8.781', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '4.072', 'nonzeros': '794', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '2', 'out_of_time': '10', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '7.07', 'w1_log10_5s': '7.04', 'w1_status': 'open', 'w2_log10_5s': '7.11', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
mention FAMILIES.md: …| [`1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---`](1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---/README.md) | open | Spaghetti | - | F11 |  |…
mention SPAGHETTI_CROSSINGS.md: …| `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` | 306 / 120048 / 87033 | 264 / 80132 / 57983 | 144 / 353 / 178 | 2^14 | 2^14 |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
