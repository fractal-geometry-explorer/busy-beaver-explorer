# 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC

summary: A bouncer on the left feeds a list of counters (01)^n separated by 1 1 1: at each new cell on the right, the j-th counter from the right loses exactly 2^j, up to a point where the list is rebuilt; when the whole list pays, a new counter is born and the wall is 2^(k+3) - 3.
family field: bouncer with a cascade of counters at rates 2, 4, 8, ...  group: G10
verdict: The question is open. At every moment the visited part grows on the right, the tape is (10)^x 1^4 (01)^n1 1^3 (01)^n2 1^3 … (01)^nk 1 0 1, and between two such moments the j-th counter from the right loses exactly 2j, for the counters up to some point from the right; beyond it the list is rebuilt. This is measured, not proved. Halting needs A on a 0 with a 1 to its right, which never happens in the first 109 steps.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 5.93&times;1018 steps (exact macro run) | [trusted] No halt in the first 4.59&times;10130 steps (region-memo accelerator) | [heuristic] Growth shape: power/sqrt | [kernel] Shift rules of the sweeps | [heuristic] The tape is a list of counters | [heuristic] The rate law: the j-th counter from the right loses 2j | [heuristic] Never one step from a halt | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The rate law is measured, not proved, and the rebuilding of the counters that cannot pay is not yet written as a map. A proof would need both, and an invariant of the counters that keeps a 1 away from the right of A when A reads 0.
explainer sections: ['list', 'rates', 'halt', 'shape', 'related-machines']

external: {"tracker": {"class": "Skelet 1-like Class 1"}, "dm_stack": {"pr": 58, "commit": "84769e6", "date": "3 December 2026", "path": "Accelerations/StackReduction/M_1RB1LC_0LCHHH_1RE1LD_1RD0LA_1RF0RC_0RA1RC.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB1LC_0LCHHH_1RE1LD_1RD0LA_1RF0RC_0RA1RC.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "7089d03", "date": "4 December 2026", "identical": true}}}
levgram: pass=True K=2 depth=19 compression=41.6 family=None depths=[0, 3017, 0, 2686, 5927, 1515, 681, 1456, 356, 188, 376, 108, 69, 93, 20, 23, 13, 6, 0, 2]
auto-sweep.tsv: {'log10_steps': '12.369', 'macro_steps': '19629000', 'schedule': '2b@0,4b@7864000,4b:o@18861000', 'result': 'open', 'prev_deepest_claim_log10': '130.7'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '9.83', 'macro': '984000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '9.77', 'macro_2': '936000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '11961344', 'log10steps': '7.08', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '50176', 'log10steps': '6.88', 'candidate_proofs': '581', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '505', 'N': '7650750', 'left_seg': '2:01', 'right_seg': '2:10', 'real': '0/1', 'flip1': '2/50', 'flip3': '1/50', 'unif': '50/50', 'iid': '34/50', 'markov': '1/50', 'lat1': '38/50', 'lat2': '7/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 3,4,5 never halt (lat1 76%)'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '11736', 'carries': '18', 'longest_carry': '8', 'letters': '23', 'four_grams': '78', 'out_conflicts_r0': '2', 'out_conflicts_r16': '3', 'in_conflicts_r0': '4', 'in_conflicts_r16': '0'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '105800000', 'log10_steps_15s': '13.688', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50794', 'sec': '2.739', 'nonzeros': '3_110', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '0', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '10.92', 'w1_log10_5s': '9.99', 'w1_status': 'open', 'w2_log10_5s': '9.75', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 4, "date": "2026-11-18", "digits": 131, "lead": "459359", "orient": "fwd", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 105}
related same_table: 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC, 1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD
mention FAMILIES.md: …| [`1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`](1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/README.md) | open | Skelet 1-like Class 1 | T52 (3) | F06 |  |…
mention followup/deepmind-pairstack.md: …| `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` | 0-runs, separators 1..2, stride 1 | NoThreeR | - | 9 | 11.3 | yes |…
mention followup/levgram.md: …| 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC | - | 2 | 19 | 42 | 2.14 | G10 |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
