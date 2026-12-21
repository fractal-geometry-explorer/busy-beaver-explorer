# 1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---

summary: A bouncer over 8-cell words: going left the head turns v = 10100100 into u = 11111010; the u side carries separators whose spacings shrink by about half from one group to the next, like the digits of a counter; sibling of 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---. Accelerated run: no halt in 2.17e13 steps.
family field: bouncer of 8-cell words + separator counter  group: G02
verdict: The question is open. Lean proves the twelve shift rules that make the leftward sweep turn v-words into u-words. The tape is a growing run of v on the left and a region of u-blocks separated by short markers on the right whose sizes form a counter-like hierarchy; the rule by which the markers move was not derived. The machine halts only on 1 D&gt; 1.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [kernel] Shift rules: v becomes u going left | [trusted] Where it can halt | [trusted] The tape at step 109 | [heuristic] A bouncer with a counter | [trusted] No closed tape language with small windows | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 2.17&middot;1013 steps (accelerated run, best mode) | [heuristic] Growth shape: exp/sqrt | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The halting pattern 1 D&gt; 1 could arise at the markers between u-blocks or at the turn; the markers' rule (how a group of gaps is rewritten when the head passes) was not derived.
explainer sections: ['tape', 'rule', 'sibling', 'halt', 'shape', 'related-machines']

external: {"tracker": {"class": "Shift-overflow structural counter"}, "dm_onesided": {"pr": 68, "commit": "32b72d0", "date": "5 December 2026", "path": "Accelerations/OneSidedWordStackReduction/M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH.lean", "compiled": {"lean": "v4.35.0-rc4", "date": "5 December 2026", "at": "32b72d0", "theorem": "BusyBeaver.M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH.has_one_sided_word_stack_reduction", "axioms": ["propext", "Classical.choice", "Quot.sound"]}}}
levgram: pass=False K=8 depth=34 compression=12.5 family=None depths=[0, 0, 30, 3, 2, 2183, 543, 251, 887, 89, 115, 86, 51, 51, 43, 27, 20, 22, 18, 12, 4, 13, 5, 7, 3, 5, 1, 3, 1, 2, 1, 2, 0, 1, 1]
auto-sweep.tsv: {'log10_steps': '13.338', 'macro_steps': '21346000', 'schedule': '8b@0,8b:o@6873000,8b:os@10524000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.31', 'macro': '1436000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.35', 'macro_2': '1562000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '10853376', 'log10steps': '7.04', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '8b', 'sample': 'edge', 'macro': '4237312', 'log10steps': '11.86', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '502', 'N': '7560120', 'left_seg': '1:0', 'right_seg': '1:1', 'real': '0/1', 'flip1': '6/50', 'flip3': '13/50', 'unif': '31/50', 'iid': '27/50', 'markov': '20/50', 'lat1': '22/50', 'lat2': '8/50', 'lat3': '15/50', 'lat4': '6/50', 'lat5': '15/50', 'lat6': '6/50', 'raw_signals': 'gaps: seg 1 (p=1 sea 1): 100% of 106 defect gaps divisible by 2'}
lap-carry-screen.tsv: {'status': 'open', 'home_side': 'L', 'lap_rule': 'each-return', 'laps': '2736', 'carries': '457', 'longest_carry': '126', 'letters': '465', 'four_grams': '577', 'out_conflicts_r0': '16', 'out_conflicts_r16': '3', 'in_conflicts_r0': '21', 'in_conflicts_r16': '3'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '169000000', 'log10_steps_15s': '9.382', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.342', 'nonzeros': '9_818', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '7', 'out_of_time': '5', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.92', 'w1_log10_5s': '7.45', 'w1_status': 'open', 'w2_log10_5s': '7.45', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---
related same_tapes: 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA
mention FAMILIES.md: …| [`1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`](1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---/README.md) | open | Shift-overflow structural counter | T86 (2) | F01 |  |…
mention followup/return-shape.md: …| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` | 17 halts, 1 blow-up |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
