# 1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA

summary: A register machine on the tape: blocks of 7-cell words w = 1111110 and long runs of 1s, which phases of bounces at the left end drain one into the other at fixed rates (one w becomes fifteen 1s), with new registers appearing as the tape grows. Accelerated run: no halt in 4.72e10 steps.
family field: multi-register linear phases (w = 1111110 and 1-runs)  group: G02
verdict: The question is open. The run is a sequence of linear phases: in each, the head bounces at the left end and moves one word w = 1111110 from a block into a run of 1s (or builds w's out of a run), at constant rates; seen to 3·109 steps. Lean proves the eight shift rules across the words. Halting needs B to read 0 with a 0 on its left; where a phase ends and the next begins is where that could happen, and the map from one phase to the next was not derived.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] Shift rules across the words | [trusted] Where it can halt | [heuristic] Linear phases | [trusted] No halt to 3·109 steps; the registers | [trusted] No closed tape language with small windows | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 4.72&middot;1010 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] Growth shape: exp/sqrt | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The phases are linear and the halting pattern 0 B&gt; 0 could only come at a change of phase; the map from one phase's end to the next phase's start (a Collatz-like map on the register values, presumably) was not derived.
explainer sections: ['tape', 'phases', 'halt', 'shape', 'related-machines']

external: {"tracker": {"class": "Quadratic Mess"}}
levgram: pass=False K=7 depth=57 compression=25.4 family=None depths=[0, 1399, 935, 8, 18, 1500, 1441, 190, 26, 86, 1, 2, 6, 3, 3, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.961', 'macro_steps': '24031000', 'schedule': '8b2@0,12b2@5818000,12b2:s@18275000,12b2:os@21961000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.46', 'macro': '1382000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.46', 'macro_2': '1378000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '612352', 'log10steps': '5.98', 'candidate_proofs': '6673', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '13448192', 'log10steps': '7.43', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '507', 'N': '7711470', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '50/50', 'iid': '35/50', 'markov': '7/50', 'lat1': '42/50', 'lat2': '6/50', 'lat3': '6/50', 'lat4': '7/50', 'lat5': '7/50', 'lat6': '10/50', 'raw_signals': 'robust: single and triple flips never halt'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '168000000', 'log10_steps_15s': '9.539', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '44811', 'sec': '8.0', 'nonzeros': '1_438', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '2', 'out_of_time': '10', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '8.10', 'w1_log10_5s': '7.60', 'w1_status': 'open', 'w2_log10_5s': '7.61', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC
mention FAMILIES.md: …| [`1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA`](1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/README.md) | open | Quadratic Mess | T109 (2) | F01 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
