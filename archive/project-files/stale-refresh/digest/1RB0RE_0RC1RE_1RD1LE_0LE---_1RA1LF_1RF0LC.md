# 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC

summary: Domains of the pairs 01 and 10 separated by about a dozen domain walls (00 or 11); sweeps flip the phase of every domain and move the walls, so the domains grow while the number of walls stays near 13; the domain lengths look irregular.
family field: domain walls in a period-2 background  group: G10
verdict: The question is open. The tape is the alternating pattern 0101... broken by a few domain walls (two equal neighbours, 00 or 11). E and A flip whole domains as they cross them (proved in Lean). In samples to 3&middot;108 steps the number of walls stays between 12 and 14 while the tape grows to 48,000 cells. How walls move, appear and annihilate is not worked out, so halting (D reading a 1) is not ruled out.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 5.10&times;1018 steps (exact macro run) | [trusted] No halt in the first 6.94&times;10128 steps (region-memo accelerator) | [heuristic] Growth shape: power/sqrt | [kernel] Crossing domains | [heuristic] A dozen walls | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The machine halts only when D reads a 1. D is entered from C on a 0 (writing 1, moving right), next to a wall. A halt needs a wall shape or a pair of walls closer than any seen. The walls' dynamics is not known. CTL (windows of 2 to 5 cells) and NGramCPS (widths 2 to 8, history, LRU) fail.
explainer sections: ['walls', 'dyn', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}, "deepmind": {"kind": "acceleration", "path": "Accelerations/M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC.lean", "how": "Transducer"}}
levgram: pass=True K=2 depth=21 compression=44.2 family=None depths=[0, 3691, 1, 1769, 4406, 1846, 451, 1100, 451, 122, 268, 116, 34, 72, 28, 22, 10, 13, 1, 3, 0, 1]
auto-sweep.tsv: {'log10_steps': '12.439', 'macro_steps': '20394000', 'schedule': '4b@0,4b:a@8374000,4b:as@12224000,4b@15787000', 'result': 'open', 'prev_deepest_claim_log10': '128.8'}
affine-sweep.tsv: {'K': '2b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '9.89', 'macro': '1110000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '9.91', 'macro_2': '1136000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '10163200', 'log10steps': '7.01', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '1979392', 'log10steps': '9.98', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '2:01', 'right_seg': '2:01', 'real': '0/1', 'flip1': '0/50', 'flip3': '1/50', 'unif': '50/50', 'iid': '50/50', 'markov': '1/50', 'lat1': '47/50', 'lat2': '48/50', 'lat3': '17/50', 'lat4': '6/50', 'lat5': '3/50', 'lat6': '4/50'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '9297', 'carries': '18', 'longest_carry': '8', 'letters': '24', 'four_grams': '77', 'out_conflicts_r0': '2', 'out_conflicts_r16': '1', 'in_conflicts_r0': '4', 'in_conflicts_r16': '0'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '110800000', 'log10_steps_15s': '13.784', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '5.419', 'nonzeros': '5_231', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '0', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '1', 'sweep_log10_30s': '11.42', 'w1_log10_5s': '10.10', 'w1_status': 'open', 'w2_log10_5s': '10.05', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 4, "date": "2026-11-18", "digits": 129, "lead": "694336", "orient": "fwd", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 66}
related same_table: 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC, 1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD
mention FAMILIES.md: …| [`1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`](1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC/README.md) | open | Skelet 1-like Class 1 | T52 (3) | F06 | DeepMind: acceleration |…
mention followup/levgram.md: …| 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC | - | 2 | 21 | 44 | - | G10 |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
