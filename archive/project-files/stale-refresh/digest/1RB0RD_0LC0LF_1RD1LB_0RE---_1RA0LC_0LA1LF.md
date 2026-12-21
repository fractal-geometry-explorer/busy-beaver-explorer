# 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF

summary: A bouncer over a background of (100)^n that carries small defects (1010, 1110, 10101010, ...): each sweep shifts the background and flips the defects between two phases, new defects are born at the right end and drift left at different speeds; it halts if A ever lands on 11 or C on 01.
family field: Bouncer with drifting defects (gliders)  group: G02
verdict: The question is open. The head sweeps between the ends over a background of 100 blocks, and the tape grows by 3 cells every few sweeps. A handful of short defects ride on the background, change phase each sweep and drift left at different speeds. Lean proves the shift rules over the background and the two halting patterns; the run has not halted in 1010 steps, but the defects' interactions are not decoded.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] Shift rules, for every length | [kernel] The two ways to halt | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/sqrt | [trusted] No halt in 1010 steps | [trusted] No halt in the first 2.72&times;1019 steps (exact macro run) | [trusted] No closed tape language from windows up to 7 | [trusted] No halt in the first 8.26&times;10139 steps (region-memo accelerator) | [heuristic] Defects drifting on a 100 background | [open] Does it halt? | [trusted] Related holdouts
open claim: Not known. What is left is how the defects behave when they meet each other or the left end, and whether any meeting puts A on 11 or C on 01.
explainer sections: ['tape', 'halting', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}}
levgram: pass=True K=3 depth=21 compression=85.6 family=None depths=[0, 8472, 1537, 2304, 5193, 693, 917, 190, 164, 263, 45, 147, 13, 24, 15, 16, 11, 4, 8, 3, 3, 1]
auto-sweep.tsv: {'log10_steps': '13.059', 'macro_steps': '19644000', 'schedule': '3b2@0,3b@7746000,3b:a@11528000,3b@14703000,3b:o@18555000', 'result': 'open', 'prev_deepest_claim_log10': '139.9'}
affine-sweep.tsv: {'K': '3b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '10.74', 'macro': '1212000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '10.72', 'macro_2': '1184000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '9964544', 'log10steps': '7.0', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '13907968', 'log10steps': '7.44', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '503', 'N': '7590270', 'left_seg': '1:0', 'right_seg': '3:001', 'real': '0/1', 'flip1': '7/50', 'flip3': '12/50', 'unif': '50/50', 'iid': '32/50', 'markov': '13/50', 'lat1': '27/50', 'lat2': '0/50', 'lat3': '2/50', 'lat4': '0/50', 'lat5': '9/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2 never halt (lat1 54%); gaps: seg 0 (p=1 sea 0): 97% of 112 defect gaps divisible by 3'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '3557', 'carries': '25', 'longest_carry': '8', 'letters': '31', 'four_grams': '102', 'out_conflicts_r0': '4', 'out_conflicts_r16': '0', 'in_conflicts_r0': '8', 'in_conflicts_r16': '0'}
rleaccel-cpp-sweep.tsv: {'K_15s': '3b', 'macro_15s': '109800000', 'log10_steps_15s': '14.474', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.523', 'nonzeros': '8_238', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '3', 'sweep_back': '1', 'sweep_log10_30s': '12.06', 'w1_log10_5s': '10.92', 'w1_status': 'open', 'w2_log10_5s': '10.74', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 3, "date": "2026-11-19", "digits": 140, "lead": "826675", "orient": "mir", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 41}
related same_table: 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---, 1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF
mention FAMILIES.md: …| [`1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF`](1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/README.md) | open | Skelet 1-like Class 1 | T40 (3) | F06 |  |…
mention followup/levgram.md: …| 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF | - | 3 | 21 | 86 | 2.14 | G02 |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
