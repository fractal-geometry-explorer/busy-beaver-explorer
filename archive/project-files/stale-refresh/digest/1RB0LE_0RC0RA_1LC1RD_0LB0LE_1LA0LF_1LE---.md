# 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---

summary: A list of (01)^n blocks separated by single 0s grows at the left end; markers (00, 10, 110) run through the list and move copies between neighbouring blocks, while the far part of the list freezes; the mirror image of 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB up to the start state.
family field: Signals on a list of (01)^n blocks: markers 0, 00, 10, 110 travel through the list and shift block lengths (mirror pair)  group: G01
verdict: The question is open. The tape is a list of blocks (01)^n separated by single 0s, with a few markers (00, 10, 110). The head sweeps over the list and the left end grows by about one block per sweep; markers travel through the list, each passage changing the lengths of the blocks it crosses by small amounts (&plusmn;1, &plusmn;2 early on, &plusmn;15, &plusmn;30, &plusmn;90 later), while the blocks at the other end freeze. It is the mirror image of 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB with another start state. The shift rules over the background are proved in Lean; no macro map is known yet.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/sqrt | [kernel] Shift rules over the (01) background | [trusted] No halt in the first 1011 steps | [trusted] No halt in the first 2.45&times;1018 steps (exact macro run) | [trusted] Same rule table as 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB | [trusted] No halt in the first 7.61&times;1029 steps (region-memo accelerator) | [heuristic] Frozen list, active front | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The marker dynamics on the list has not been reduced to a map.
explainer sections: ['markers', 'shape', 'related-machines']

external: {"tracker": {"class": "Chaotic Ack-like Bell"}}
levgram: pass=False K=2 depth=63 compression=2039.9 family=None depths=[0, 618184, 264, 1258767, 414659, 153, 90470, 215981, 83, 197598, 48049, 30, 30509, 37719, 40, 40201, 17480, 31, 30079, 18225, 19, 668, 154, 15, 346, 243, 5, 5, 135, 7, 137, 911, 14, 1312, 445, 12, 858, 2559, 6, 1749, 2, 6, 295, 336, 11, 50, 31, 5, 32, 4, 6, 6, 1, 4, 3, 2, 9, 27, 18, 5, 5, 1, 4, 3]
auto-sweep.tsv: {'log10_steps': '13.413', 'macro_steps': '24088000', 'schedule': '2@0,6@5417000,6:a@13069000', 'result': 'open', 'prev_deepest_claim_log10': '29.9'}
affine-sweep.tsv: {'K': '2', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '11.14', 'macro': '1328000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '11.14', 'macro_2': '1322000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14808064', 'log10steps': '7.17', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '5880832', 'log10steps': '11.51', 'candidate_proofs': '2427', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '2:10', 'right_seg': '1:1', 'real': '0/1', 'flip1': '38/50', 'flip3': '46/50', 'unif': '50/50', 'iid': '50/50', 'markov': '14/50', 'lat1': '50/50', 'lat2': '50/50', 'lat3': '50/50', 'lat4': '50/50', 'lat5': '50/50', 'lat6': '50/50'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '7370', 'carries': '19', 'longest_carry': '6', 'letters': '24', 'four_grams': '87', 'out_conflicts_r0': '3', 'out_conflicts_r16': '0', 'in_conflicts_r0': '6', 'in_conflicts_r16': '2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2', 'macro_15s': '132000000', 'log10_steps_15s': '15.231', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.838', 'nonzeros': '36_538', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '0', 'sweep_log10_30s': '11.47', 'w1_log10_5s': '11.16', 'w1_status': 'open', 'w2_log10_5s': '11.14', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 6, "date": "2026-11-19", "digits": 30, "lead": "761514", "orient": "fwd", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 95}
related same_table: 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB, 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---
mention FAMILIES.md: …| [`1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---`](1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---/README.md) | open | Chaotic Ack-like Bell | T28 (3) | F06 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
