# 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB

summary: A list of (01)^n blocks separated by single 0s grows at the right end; markers (00, 10, 110) run through the list and move copies between neighbouring blocks, while the far part of the list freezes; the mirror image of 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE--- up to the start state.
family field: Signals on a list of (01)^n blocks: markers 0, 00, 10, 110 travel through the list and shift block lengths (mirror pair)  group: G01
verdict: The question is open. The tape is a list of blocks (01)^n separated by single 0s, with a few markers (00, 10, 110). The head sweeps over the list and the right end grows by about one block per sweep; markers travel through the list, each passage changing the lengths of the blocks it crosses by small amounts (&plusmn;1, &plusmn;2 early on, &plusmn;15, &plusmn;30, &plusmn;90 later), while the blocks at the other end freeze. It is the mirror image of 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE--- with another start state. The shift rules over the background are proved in Lean; no macro map is known yet.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/sqrt | [kernel] Shift rules over the (01) background | [trusted] No halt in the first 1011 steps | [trusted] No halt in the first 1.23&times;1018 steps (exact macro run) | [trusted] Same rule table as 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE--- | [heuristic] Frozen list, active front | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The marker dynamics on the list has not been reduced to a map.
explainer sections: ['markers', 'shape', 'related-machines']

external: {"tracker": {"class": "Chaotic Ack-like Bell"}}
levgram: pass=False K=2 depth=63 compression=1838.4 family=None depths=[0, 881604, 231, 553900, 373915, 190, 483723, 163808, 54, 23019, 66503, 48, 121736, 62264, 22, 1849, 10960, 27, 13453, 9683, 45, 6680, 3418, 11, 3308, 1325, 9, 1327, 122, 11, 174, 84, 10, 502, 566, 14, 1810, 2145, 20, 804, 1604, 11, 3049, 1793, 5, 4, 1, 5, 5, 1, 4, 3, 2, 5, 4, 398, 8, 746, 348, 3, 3, 3, 6, 7]
auto-sweep.tsv: {'log10_steps': '13.149', 'macro_steps': '24991000', 'schedule': '2@0,8@13906000,8:a@17557000', 'result': 'open', 'prev_deepest_claim_log10': '18.1'}
affine-sweep.tsv: {'K': '2', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '10.04', 'macro': '1362000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '10.02', 'macro_2': '1300000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14687232', 'log10steps': '7.17', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '4837376', 'log10steps': '11.6', 'candidate_proofs': '2998', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '2:10', 'right_seg': '2:01', 'real': '0/1', 'flip1': '34/50', 'flip3': '43/50', 'unif': '50/50', 'iid': '50/50', 'markov': '20/50', 'lat1': '50/50', 'lat2': '50/50', 'lat3': '50/50', 'lat4': '50/50', 'lat5': '50/50', 'lat6': '50/50'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '6084', 'carries': '18', 'longest_carry': '6', 'letters': '22', 'four_grams': '78', 'out_conflicts_r0': '3', 'out_conflicts_r16': '0', 'in_conflicts_r0': '5', 'in_conflicts_r16': '1'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2', 'macro_15s': '142200000', 'log10_steps_15s': '14.569', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.788', 'nonzeros': '45_348', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '0', 'sweep_log10_30s': '11.61', 'w1_log10_5s': '10.90', 'w1_status': 'open', 'w2_log10_5s': '10.03', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
related same_table: 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---, 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---
mention FAMILIES.md: …| [`1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB`](1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/README.md) | open | Chaotic Ack-like Bell | T28 (3) | F06 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
