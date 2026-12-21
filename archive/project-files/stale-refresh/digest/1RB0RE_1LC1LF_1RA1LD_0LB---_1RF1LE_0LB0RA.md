# 1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA

summary: A list of blocks of 110 words: between visits of the head to the left end, block i shrinks by about 4^i, and blocks that run out are rebuilt; this behaves like a base-4 counter whose digits are block lengths.
family field: base-4 counter on block lengths (block list)  group: G06
verdict: The question is open. The tape is a list of blocks of the word 110, and a zigzag at each block boundary moves units from one block to the next. Each time the head returns to the left end, block i (counted from the left, i = 0, 1, 2, ...) has lost about 4i words, so the list acts like a base-4 counter. Lean proves the two shift rules of a sweep. The map on lists, with its carries and new blocks, has not been worked out.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 1.68&times;1019 steps (exact macro run) | [kernel] Shift rules of a sweep | [trusted] Lists at the left end | [trusted] The exact law between refills | [trusted] No halt in the first 1.72&times;10333 steps (region-memo accelerator) | [heuristic] A base-4 counter | [open] Does it halt from blank tape?
open claim: Not known. The machine halts if D reads a 1.
explainer sections: ['words', 'shape']

external: {"tracker": {"class": "Skelet 1-like Class 1"}, "dm_stack": {"pr": 58, "commit": "84769e6", "date": "3 December 2026", "path": "Accelerations/StackReduction/M_1RB0RE_1LC1LF_1RA1LD_0LBHHH_1RF1LE_0LB0RA.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB0RE_1LC1LF_1RA1LD_0LBHHH_1RF1LE_0LB0RA.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "7089d03", "date": "4 December 2026", "identical": true}}}
families.json: R04 Base-4 counters with countdown timers (Skelet 1-like) {"m": "1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA", "id": 129533, "st": "open", "tc": "Skelet 1-like Class 1", "old": "F06", "set": "T111", "set_size": 2, "folder": "holdouts/1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA", "pr": [], "map": false, "dm": ""}
levgram: pass=True K=3 depth=25 compression=4707.4 family=R04 depths=[0, 1, 15, 1061805, 368672, 353922, 18445, 71882, 5759, 5538, 295, 1110, 95, 87, 10, 14, 5, 0, 1, 1, 3, 0, 1, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '11.364', 'macro_steps': '3744000', 'schedule': '6b@0,12b@1466000,12b:a@2490000,12b:o@3571000', 'result': 'open', 'prev_deepest_claim_log10': '333.2'}
affine-sweep.tsv: {'K': '3b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '9.44', 'macro': '504000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '9.46', 'macro_2': '532000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14744576', 'log10steps': '7.17', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '14811136', 'log10steps': '7.47', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:0', 'right_seg': '1:0', 'real': '0/1', 'flip1': '17/50', 'flip3': '31/50', 'unif': '49/50', 'iid': '49/50', 'markov': '14/50', 'lat1': '46/50', 'lat2': '5/50', 'lat3': '1/50', 'lat4': '3/50', 'lat5': '3/50', 'lat6': '4/50', 'raw_signals': 'gaps: seg 0 (p=1 sea 0): 96% of 156 defect gaps divisible by 3'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'R', 'lap_rule': 'each-return', 'laps': '10180', 'carries': '15', 'longest_carry': '4', 'letters': '20', 'four_grams': '66', 'out_conflicts_r0': '2', 'out_conflicts_r16': '0', 'in_conflicts_r0': '4', 'in_conflicts_r16': '2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '36400000', 'log10_steps_15s': '13.395', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.55', 'nonzeros': '4_949', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '3', 'sweep_back': '1', 'sweep_log10_30s': '10.37', 'w1_log10_5s': '9.70', 'w1_status': 'open', 'w2_log10_5s': '9.54', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 3, "date": "2026-11-18", "digits": 334, "lead": "172684", "orient": "mir", "result": "running", "seconds": 1201, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 20}
mention FAMILIES.md: …| [`1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA`](1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA/README.md) | open | Skelet 1-like Class 1 | T111 (2) | F06 |  |…
mention followup/deepmind-pairstack.md: …| `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` | 1-runs, separators 1..2, stride 1 | - | - | 9 | 11.0 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
