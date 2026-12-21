# 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC

summary: A big block (10)^B grows at the left end and is copied down a cascade of blocks of sizes about B/4, B/4, B/8, B/16, B/32, ..., which ends in an irregular region on the right that grows slowly. Accelerated run: no halt in 4.59e13 steps.
family field: halving cascade of blocks with an irregular end  group: G10
verdict: The question is open. The tape is a geometric cascade: a block (10)^B, then blocks of about B/4, B/4, B/8, B/16, …, all growing in proportion to B, then an irregular end. The cascade is measured, not proved; the irregular end looks chaotic. Halting needs D on a 1; D is entered only from C on a 0, and in the first 3·106 steps it never lands on a 1.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 4.59&middot;1013 steps (accelerated run, blocks of 4 and a back symbol) | [heuristic] Growth shape: power/sqrt | [kernel] Shift rules of the sweeps | [heuristic] A halving cascade | [heuristic] An irregular end | [heuristic] Never one step from a halt | [open] Does it halt from blank tape?
open claim: Not known. The cascade suggests a binary counter whose low digits form the irregular end; halting would be decided there, in a region whose rules are not understood.
explainer sections: ['cascade', 'mess', 'halt', 'shape']

external: {"tracker": {"class": "Structural counter + chaotic edge"}}
levgram: pass=False K=2 depth=63 compression=3.5 family=None depths=[0, 6, 82, 7, 8, 82, 223, 870, 444, 9, 439, 11, 220, 216, 5, 206, 215, 113, 11, 111, 4, 8, 78, 9, 14, 10, 8, 16, 43, 13, 10, 9, 12, 19, 9, 10, 5, 14, 11, 6, 16, 10, 8, 7, 14, 9, 11, 6, 9, 12, 8, 10, 6, 13, 9, 6, 3, 7, 5, 9, 2, 1, 7, 2]
auto-sweep.tsv: {'log10_steps': '9.462', 'macro_steps': '3550000', 'schedule': '6b2@0,8b@2573000,12b@3111000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '8.00', 'macro': '648000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.99', 'macro_2': '638000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '5860352', 'log10steps': '6.77', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '2732032', 'log10steps': '8.66', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '2:10', 'right_seg': '1:1', 'real': '0/1', 'flip1': '11/50', 'flip3': '12/50', 'unif': '50/50', 'iid': '50/50', 'markov': '3/50', 'lat1': '39/50', 'lat2': '5/50', 'lat3': '11/50', 'lat4': '7/50', 'lat5': '9/50', 'lat6': '15/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '31600000', 'log10_steps_15s': '11.443', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '6.491', 'nonzeros': '997', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '8.61', 'w1_log10_5s': '8.27', 'w1_status': 'open', 'w2_log10_5s': '8.20', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
mention FAMILIES.md: …| [`1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`](1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC/README.md) | open | Structural counter + chaotic edge | - | F08 |  |…
mention LEADS-50(5 Dec): …| 29 | 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF and 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC | Same summary (a block (10)^B copied down a cascade B/4, B/4, B/8, ...): run the reduced-equivalence screen on the pair, decode the cascade as a halving list map. | Probable twins, untouched since 8 Nov; one decode or Lean equivalence covers both. | M |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
