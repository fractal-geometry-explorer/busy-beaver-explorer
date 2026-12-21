# 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF

summary: A big block (10)^B grows at the left end and is copied down a cascade of blocks of sizes about B/4, B/4, B/8, B/16, B/32, ..., which ends in an irregular region on the right that grows slowly. Accelerated run: no halt in 2.61e13 steps.
family field: halving cascade of blocks with an irregular end  group: G10
verdict: The question is open. The tape is a geometric cascade: a block (10)^B, then blocks of about B/4, B/4, B/8, B/16, …, all growing in proportion to B, then an irregular end. The cascade is measured, not proved; the irregular end looks chaotic. Halting needs E on a 1; E is entered from D, and in the first 3·106 steps it never lands on a 1.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 2.61&middot;1013 steps (accelerated run, blocks of 4) | [heuristic] Growth shape: power/sqrt | [kernel] Shift rules of the sweeps | [heuristic] A halving cascade | [heuristic] An irregular end | [heuristic] Never one step from a halt | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The cascade suggests a binary counter whose low digits form the irregular end; halting would be decided there, in a region whose rules are not understood.
explainer sections: ['cascade', 'mess', 'halt', 'shape', 'related-machines']

external: {"tracker": {"class": "Structural counter + chaotic edge"}}
levgram: pass=False K=4 depth=63 compression=6.0 family=None depths=[0, 0, 0, 21, 10, 23, 14, 20822, 20812, 11, 6, 6, 10, 8, 3, 5, 20811, 41610, 11, 18, 4, 5, 10, 7, 6, 15, 5205, 10406, 5207, 8, 4, 2605, 1794, 2115, 2609, 1629, 498, 982, 985, 651, 859, 1669, 694, 797, 843, 410, 529, 514, 723, 503, 534, 481, 317, 470, 437, 480, 444, 413, 461, 452, 382, 357, 344, 357]
auto-sweep.tsv: {'log10_steps': '9.365', 'macro_steps': '3950000', 'schedule': '6b3@0,8b@3082000,12@3590000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.91', 'macro': '676000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.87', 'macro_2': '636000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14383104', 'log10steps': '7.16', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '3440640', 'log10steps': '9.06', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '1:0', 'right_seg': '2:01', 'real': '0/1', 'flip1': '6/50', 'flip3': '20/50', 'unif': '50/50', 'iid': '49/50', 'markov': '0/50', 'lat1': '41/50', 'lat2': '34/50', 'lat3': '28/50', 'lat4': '22/50', 'lat5': '21/50', 'lat6': '16/50', 'raw_signals': 'order: markov never halts but iid does (98%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4', 'macro_15s': '36800000', 'log10_steps_15s': '11.513', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.774', 'nonzeros': '1_061', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '8.62', 'w1_log10_5s': '8.01', 'w1_status': 'open', 'w2_log10_5s': '8.00', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F08"}
related same_table: 1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---
mention FAMILIES.md: …| [`1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF`](1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/README.md) | open | Structural counter + chaotic edge | T12 (4) | F08 |  |…
mention followup/return-shape.md: …| `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` | 15 halts, 2 blow-ups, 1 nonterminal limit |…
mention LEADS-50(5 Dec): …| 29 | 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF and 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC | Same summary (a block (10)^B copied down a cascade B/4, B/4, B/8, ...): run the reduced-equivalence screen on the pair, decode the cascade as a halving list map. | Probable twins, untouched since 8 Nov; one decode or Lean equivalence covers both. | M |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
