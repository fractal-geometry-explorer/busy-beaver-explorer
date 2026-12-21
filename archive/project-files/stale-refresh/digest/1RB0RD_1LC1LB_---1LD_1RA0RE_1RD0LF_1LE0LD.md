# 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD

summary: A long run of 10 pairs on the left grows steadily; behind it the tape is a word of 10-pair counters separated by two kinds of markers, 1^2 0 and 1 0^2, rewritten by sweeps. Accelerated run: no halt in 4.60e9 steps.
family field: array of (10)-counters behind a growing (10) run  group: G13
verdict: The question is open. Lean proves no halt in the first 107 steps, the C simulator none in 109. The macro structure described below is observed in the simulation, not proved.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 4.60&middot;109 steps (accelerated run, blocks of 2 and a back symbol) | [heuristic] Growth shape: fixed/linear | [heuristic] A row of pair counters | [kernel] Shift rules, for every n | [trusted] A six-step counter at the left end | [trusted] Size of the tape description (family screen) | [heuristic] Proposed family: F11, defect gases and irregular zones | [open] Does it halt from blank tape?
open claim: Not known. No macro rule has been proved for this machine yet; see the README's Later section for the next steps.
explainer sections: ['what', 'halt', 'phase2', 'screen', 'shape']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=2 depth=63 compression=1.7 family=None depths=[0, 2107, 2294, 4101, 10, 2, 32, 7, 62, 5, 58, 21, 53, 28, 63, 34, 64, 32, 40, 60, 60, 44, 37, 55, 48, 39, 47, 60, 63, 56, 43, 59, 38, 46, 42, 66, 60, 50, 37, 54, 52, 35, 39, 39, 47, 36, 48, 48, 45, 31, 40, 51, 34, 52, 40, 31, 40, 34, 39, 44, 45, 45, 34, 42]
auto-sweep.tsv: {'log10_steps': '7.918', 'macro_steps': '4527000', 'schedule': '2b3@0,8b@3291000,12b@3836000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '2b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.04', 'macro': '956000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.05', 'macro_2': '968000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '14686208', 'log10steps': '7.17', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '6968320', 'log10steps': '7.68', 'candidate_proofs': '6', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '509', 'N': '7772430', 'left_seg': '2:10', 'right_seg': '2:01', 'real': '0/1', 'flip1': '1/50', 'flip3': '2/50', 'unif': '21/50', 'iid': '1/50', 'markov': '0/50', 'lat1': '3/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '79200000', 'log10_steps_15s': '8.865', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '7.028', 'nonzeros': '1_557', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '2', 'out_of_time': '10', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '1', 'sweep_log10_30s': '7.42', 'w1_log10_5s': '7.13', 'w1_status': 'open', 'w2_log10_5s': '7.25', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F09"}
mention FAMILIES.md: …| [`1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`](1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/README.md) | open | Unknown | - | F09 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
