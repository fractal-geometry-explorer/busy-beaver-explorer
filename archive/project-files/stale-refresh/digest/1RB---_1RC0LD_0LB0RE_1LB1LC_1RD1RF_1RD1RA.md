# 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA

summary: Tape of 10s and 110s holding three counters; in long phases one counter is drained into the other two at fixed rates (+6, +1, −2 per cycle), and each phase sets up the next about 3.9 times larger. Accelerated run: no halt in 6.91e21 steps.
family field: three-counter transfer machine in growing phases  group: G13
verdict: The question is open. Lean proves no halt in the first 10,000 steps by the kernel alone and in the first 107 with native_decide; the C simulator finds no halt in the first 109 steps. Where a halt would come from. The machine halts only in state A reading 1, which needs C to read a 1 followed by three more 1s: C, E, F and A then each read a 1 in turn. A tape made of 10 and 110 never has three 1s in a row; only the transition phases write longer blocks of 1s, and C has never met one. What a proof needs. The main loop is an exact linear rule and should be provable for all block sizes; the transition phase between loops is not yet understood well enough to state as a rule.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 6.91&middot;1021 steps (accelerated run, blocks of 6 and a back symbol) | [trusted] The main loop | [trusted] Growing phases | [trusted] C never sees four 1s | [heuristic] Growth shape: fixed/power | [open] Does it halt from blank tape?
open claim: Not known. The main loop is regular, but the transition between loops is not understood exactly.
explainer sections: ['loop', 'phases', 'halt', 'shape']

external: {"tracker": {"class": "Cubic Mess"}, "dm_stack": {"pr": 57, "commit": "477ddee", "date": "2 December 2026", "path": "Accelerations/StackReduction/M_1RBHHH_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "3 December 2026", "at": "84769e6", "theorem": "BusyBeaver.M_1RBHHH_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA.has_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, "main": {"commit": "7089d03", "merge": "6956fc5", "date": "4 December 2026", "identical": true}}}
levgram: pass=False K=6 depth=8 compression=3.8 family=None depths=[0, 2, 104, 121, 225, 99, 43, 1, 1]
auto-sweep.tsv: {'result': 'timeout', 'prev_deepest_claim_log10': '14.4'}
affine-sweep.tsv: {'K': '2b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '8.80', 'macro': '1514000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '8.82', 'macro_2': '1570000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '644096', 'log10steps': '5.81', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '12322816', 'log10steps': '9.89', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '508', 'N': '7741920', 'left_seg': '2:01', 'right_seg': '1:1', 'real': '0/1', 'flip1': '10/50', 'flip3': '27/50', 'unif': '48/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '48/50', 'lat2': '50/50', 'lat3': '50/50', 'lat4': '50/50', 'lat5': '50/50', 'lat6': '50/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '73800000', 'log10_steps_15s': '18.659', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '2.548', 'nonzeros': '5_155', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '7', 'out_of_time': '5', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '1', 'sweep_log10_30s': '9.76', 'w1_log10_5s': '9.05', 'w1_status': 'open', 'w2_log10_5s': '9.05', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F10"}
mention FAMILIES.md: …| [`1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`](1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/README.md) | open | Cubic Mess | - | F10 |  |…
mention followup/auto-mode.md: …210 s hard limit (`1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD`, `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`).…
mention followup/warm-history-ngram.md: …| 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA | `Ind` |…
mention followup/deepmind-pairstack.md: …| `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` | 1-runs, separators 1..2, stride 1 | - | - | 9 | 8.6 |  |…
mention followup/invariant-transfer.md: …1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA fails on the holdout with the budget (100,000) at which it proves a sibling in 8 seconds,…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
