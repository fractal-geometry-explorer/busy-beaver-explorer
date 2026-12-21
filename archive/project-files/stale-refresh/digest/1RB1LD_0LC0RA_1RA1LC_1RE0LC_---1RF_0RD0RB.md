# 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB

summary: An irregular region of ones-runs (mostly 2, 6 and 10 long) that is rewritten by signals of every range, beside a tail of 10s that the head zigzags across once per tick; both grow linearly in the number of ticks. Accelerated run: no halt in 4.14e10 steps.
family field: irregular region beside a growing block  group: G06
verdict: The question is open. After step 43,506 the left end of the tape never moves again. The tape is an irregular region of ones-runs separated by single 0s, then a tail (10)^n. Each tick the head zigzags left across the tail and runs back, adding a cell. The two sweeps are proved in Lean. Unlike a counter, the irregular region grows in proportion to the number of ticks, and a tick can rewrite it at any depth. No structure that would decide halting has been found.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 4.14&middot;1010 steps (accelerated run, blocks of 6 and a back symbol) | [heuristic] Growth shape: fixed/sqrt | [kernel] The sweeps across the tail | [trusted] Both parts grow linearly in the ticks | [trusted] What the irregular region is made of | [trusted] Rewrites at every depth | [heuristic] Why it is hard | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. The open part is the dynamics of the irregular region.
explainer sections: ['shape', 'words', 'growth', 'open']

external: {"tracker": {"class": "Unknown"}, "dm_stack": {"pr": 57, "commit": "477ddee", "date": "2 December 2026", "path": "Accelerations/StackReduction/M_1RB1LD_0LC0RA_1RA1LC_1RE0LC_HHH1RF_0RD0RB.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RB1LD_0LC0RA_1RA1LC_1RE0LC_HHH1RF_0RD0RB.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "6956fc5", "date": "4 December 2026", "identical": true}}}
levgram: pass=False K=2 depth=63 compression=1.4 family=None depths=[0, 2, 4823, 3, 12, 864, 260, 353, 44, 582, 36, 284, 35, 34, 33, 37, 37, 36, 24, 22, 24, 26, 27, 20, 27, 36, 24, 31, 16, 25, 22, 24, 20, 12, 34, 15, 16, 25, 15, 17, 18, 21, 13, 23, 13, 24, 11, 22, 12, 14, 12, 15, 15, 19, 12, 12, 16, 11, 13, 19, 11, 17, 14, 13]
auto-sweep.tsv: {'log10_steps': '8.586', 'macro_steps': '8996000', 'schedule': '8b@0,12b2@2423000,10b@4151000,10b:a@6177000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.26', 'macro': '710000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.23', 'macro_2': '644000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '433152', 'log10steps': '5.67', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '10876928', 'log10steps': '7.92', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '501', 'N': '7530030', 'left_seg': '1:1', 'right_seg': '2:10', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '50/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '0/50', 'lat2': '0/50', 'lat3': '0/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'blocklang: iid and markov block resamples never halt (unif 100%); robust: single and triple flips never halt'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '82600000', 'log10_steps_15s': '9.298', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '40280', 'sec': '8.001', 'nonzeros': '1_533', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '1', 'out_of_time': '3', 'hung': '2', 'no_seed': '6', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '7.69', 'w1_log10_5s': '7.34', 'w1_status': 'open', 'w2_log10_5s': '7.32', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "F", "M": "", "E": "010", "D1": "111", "q2": "C", "M2": "", "F": "011", "D0": "110", "cnt": 1916, "nmax": 6}}, "family": "F11"}
mention FAMILIES.md: …| [`1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB`](1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/README.md) | open | Unknown | - | F11 |  |…
mention followup/deepmind-pairstack.md: …| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | 1-runs, separators 1..2, stride 1 | Inv5 | - | 9 | 8.6 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
