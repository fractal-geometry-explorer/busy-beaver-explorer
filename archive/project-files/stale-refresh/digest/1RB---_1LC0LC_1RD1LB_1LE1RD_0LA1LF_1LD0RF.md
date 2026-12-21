# 1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF

summary: A chain of base-4 digits, each with a growing wall of 110101 words, that gains new top digits in front of a frozen last stretch of tape; block rules and the single halting pattern proved, the counter itself not yet.
family field:   group: bouncer-counter
verdict: Open, with strong evidence that it never halts. The tape is a list of blocks of 1s; the head alternates between a pass to the right that erases every other block and a sweep to the left that rebuilds them. Lean proves these block rules for all block lengths, and that the sweep meeting a gap of exactly four 0s halts; reading the table backwards, that is the only way to the halt. In 2&middot;1010 steps every gap met there is odd. The counter built from these rules (a chain of units, each a quarter as fast as the one before) is described from the run but not yet proved.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 2.48&times;1015 steps (exact macro run) | [heuristic] Growth shape: fixed/sqrt | [trusted] Runs growing at powers of 4 | [kernel] Block rules of the two passes | [kernel] The halting pattern | [trusted] The rules against the run, 2&middot;1010 steps | [heuristic] A chain of base-4 units | [kernel] Block rules of the two passes | [kernel] The halting pattern | [trusted] The rules against the run, 2&middot;1010 steps | [heuristic] A chain of base-4 units | [trusted] Counter jumps through the first overflow, to 1.372&middot;1015 steps | [open] Does it halt from blank tape?
open claim: Missing: the rules of a whole round through a chain of units of any length (digit phases, the carry between units, the birth of a new top unit), and an invariant closed under them that keeps every gap met by B odd. The run to 2&middot;1010 steps (and an outside accelerated run to 1017, not checked here) shows no halt.
explainer sections: ['blocks', 'halt', 'counter', 'shape']

external: {"tracker": {"class": "Shift-overflow structural counter"}}
families.json: R04 Base-4 counters with countdown timers (Skelet 1-like) {"m": "1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF", "id": 130302, "st": "open", "tc": "Shift-overflow structural counter", "old": "F06", "set": "T133", "set_size": 1, "folder": "holdouts/1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF", "pr": [], "map": false, "dm": ""}
levgram: pass=False K=6 depth=62 compression=16.8 family=R04 depths=[0, 0, 2, 2, 1, 3, 6, 2, 0, 0, 0, 2, 1, 4, 12, 7, 3, 1, 585, 1166, 1166, 1, 2, 3, 5, 1, 0, 0, 1, 1, 2, 2, 0, 1, 1, 2, 1, 2, 1, 1, 145, 145, 574, 287, 144, 0, 1, 3, 0, 2, 0, 1, 1, 0, 2, 1, 0, 1, 0, 0, 1, 1, 1]
auto-sweep.tsv: {'log10_steps': '12.276', 'macro_steps': '20929000', 'schedule': '6b2@0,6b2:a@7863000,12b3@11750000,12b@14959000,12b:a@18193000', 'result': 'open', 'prev_deepest_claim_log10': '15.4'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '9.28', 'macro': '1082000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '9.26', 'macro_2': '1056000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '1829888', 'log10steps': '6.43', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '14455808', 'log10steps': '7.66', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '2/50', 'flip3': '4/50', 'unif': '43/50', 'iid': '25/50', 'markov': '27/50', 'lat1': '26/50', 'lat2': '3/50', 'lat3': '5/50', 'lat4': '6/50', 'lat5': '9/50', 'lat6': '3/50', 'raw_signals': 'gaps: seg 1 (p=1 sea 1): 100% of 61 defect gaps divisible by 2'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '3297', 'carries': '718', 'longest_carry': '146', 'letters': '757', 'four_grams': '980', 'out_conflicts_r0': '45', 'out_conflicts_r16': '3', 'in_conflicts_r0': '21', 'in_conflicts_r16': '11'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '121200000', 'log10_steps_15s': '13.376', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '5.85', 'nonzeros': '2_668', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '1', 'out_of_time': '9', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '10.49', 'w1_log10_5s': '9.59', 'w1_status': 'open', 'w2_log10_5s': '9.80', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F06"}
regaccel: {"K": 6, "date": "2026-11-19", "digits": 16, "lead": "136918", "orient": "fwd", "result": "running", "seconds": 1200, "snap_bad": 0, "snap_steps": 2000000000, "snapshots": 13}
mention FAMILIES.md: …| [`1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF`](1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF/README.md) | open | Shift-overflow structural counter | - | F06 |  |…
mention followup/warm-history-ngram.md: …| 1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF | `RWL_mod` |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
