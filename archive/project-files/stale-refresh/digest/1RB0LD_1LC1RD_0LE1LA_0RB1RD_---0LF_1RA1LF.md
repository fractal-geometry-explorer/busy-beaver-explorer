# 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF

summary: A gap sweeps leftwards through blocks of 1s, splitting each even block between its neighbours and closing on the first odd one; proved in Lean: it halts iff some sweep carries a power of two to the left end of the tape, which no sweep did in 10<sup>11</sup> sweeps.
family field: gap sweeping through blocks (carry chain); halts iff a power of 2 reaches the left end  group: G05
verdict: The question is open, and reduced in Lean to a question about one carry chain. The tape is a row of blocks of 1s with one moving gap; Lean proves (kernel) that the machine follows a block machine and halts if and only if the block machine halts (halts_iff), which happens exactly when a sweep reaches the left end of the tape carrying a block whose size is a power of two (mstep_halt_iff, wall_chain, wall_odd). With native_decide: no halt in the first 2.2&middot;1014 steps. The block machine run in C: no halt in the first 1011 sweeps (1.95&middot;1022 steps); only 17 sweeps in all reached the left end, carrying 3, 3, 7, 9, 25, 23, 26, 106, 1292, 649, 7148, 94000, 281084, 6578056, 283561618, 7939115926, 10931368378, none a power of two.
claims: [kernel] The halting configurations | [kernel] The rules of a gap | [kernel] The block machine | [kernel] The rules cover the whole run | [kernel] Halting reduced to the block machine | [kernel] Where it halts: a power of two at the left end | [native] No halt in the first 2.2&middot;1014 steps | [native] No halt in the first 107 steps, directly | [trusted] The block machine agrees with the machine | [trusted] No halt in the first 1011 sweeps | [heuristic] Why it probably never halts | [open] Does it halt from blank tape? | [trusted] No halt in the first 6.35·1016 steps (accelerated run)
open claim: Open: equivalent (in Lean) to whether a sweep ever carries a power of two to the left end. The carried values depend on the parities of all blocks, a Collatz-like question with no visible invariant that excludes powers of two.
explainer sections: ['shape', 'tape', 'round', 'sweep', 'counter', 'halt', 'proved']

external: {"tracker": {"class": "Cubic Mess"}, "deepmind": {"kind": "acceleration", "path": "Accelerations/M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF.lean", "how": "Stacked"}}
levgram: pass=False K=2 depth=46 compression=562.4 family=None depths=[0, 42742, 42742, 1, 42742, 1, 2, 3, 0, 21371, 1, 16026, 1, 2671, 3, 1336, 0, 338, 0, 415, 0, 294, 1, 143, 0, 67, 0, 38, 0, 22, 1, 7, 0, 5, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '11.667', 'macro_steps': '4683000', 'schedule': '6b3@0,6b3:o@1847000,5b3@2658000,5b3:o@3626000,5b3:os@4534000', 'result': 'open', 'prev_deepest_claim_log10': '16.8'}
affine-sweep.tsv: {'K': '5b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '9.56', 'macro': '936000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '9.55', 'macro_2': '902000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '1239040', 'log10steps': '9.45', 'candidate_proofs': '23', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '5680128', 'log10steps': '10.59', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '505', 'N': '7650750', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '1/50', 'flip3': '0/50', 'unif': '0/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '0/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'inert: no halt even on uniform random bulk'}
rleaccel-cpp-sweep.tsv: {'K_15s': '1b', 'macro_15s': '116000000', 'log10_steps_15s': '13.659', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.295', 'nonzeros': '8_661', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '8', 'out_of_time': '4', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '5', 'sweep_back': '1', 'sweep_log10_30s': '10.32', 'w1_log10_5s': '9.58', 'w1_status': 'open', 'w2_log10_5s': '9.98', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '13'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
mention FAMILIES.md: …| [`1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`](1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/README.md) | open | Cubic Mess | - | F10 | DeepMind: acceleration |…
mention followup/one-counter-ctl.md: …`1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`. Spacer had nothing to work on.…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
