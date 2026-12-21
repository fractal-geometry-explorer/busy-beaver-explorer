# 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA

summary: Two-sided bouncer over short blocks of 1s (lengths 2 to 7) separated by single 0s, with runs of 0111/1110; the head works in local zig-zags and the content looks random. Open. Accelerated run: no halt in 3.78e10 steps.
family field: chaotic two-sided bouncer, short runs  group: G08
verdict: The question is open. Lean proves two of the shift rules the run uses and the situations that lead to a halt (kernel), and no halt in the first 107 steps (native_decide); the C simulator finds no halt in 109 steps. What it does. The tape is a list of short blocks of 1s (lengths 2 to 7) separated by single 0s, with a few runs of the words 0111 and 1110. The head does not sweep the whole tape in one go: it travels in zig-zags, for example leftwards 8 cells every 44 steps, rewriting the blocks it passes, and the right end advances 8 cells at a time. The list of block lengths has no visible order. Where a halt would come from. Only F reading a 0 halts. F is entered from B or E reading a 1, so 0 B&gt;1 and 0 E&gt;1 halt at once. In 2&middot;108 steps F always reads a 1.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 3.78&middot;1010 steps (accelerated run, blocks of 4 and a back symbol) | [heuristic] Growth shape: sqrt/sqrt | [kernel] Shift rules | [kernel] The halting situations | [trusted] F never reads a 0 in 2&middot;108 steps | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. No macro structure is known: the tape content looks random and the decider pipeline (including NGramCPS with n &le; 10 here) leaves it open.
explainer sections: ['moves', 'halt', 'shape']

external: {"tracker": {"class": "Spaghetti"}}
levgram: pass=False K=4 depth=63 compression=2.4 family=None depths=[0, 0, 2, 7, 14, 32, 33, 18, 18, 1210, 17, 14, 17, 16, 12, 13, 15, 11, 12, 10, 10, 18, 9, 9, 9, 9, 11, 11, 6, 14, 8, 5, 81, 83, 45, 46, 44, 41, 41, 7, 46, 46, 6, 39, 40, 11, 37, 2, 1, 38, 38, 42, 4, 5, 75, 6, 39, 5, 4, 3, 5, 36, 2, 7]
auto-sweep.tsv: {'log10_steps': '8.505', 'macro_steps': '2087000', 'schedule': '8b3@0,8b@781000,12b@1407000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '5b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.03', 'macro': '858000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.06', 'macro_2': '924000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '406528', 'log10steps': '5.67', 'candidate_proofs': '14350', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '8494080', 'log10steps': '7.25', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '1:1', 'real': '0/1', 'flip1': '18/50', 'flip3': '31/50', 'unif': '50/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '50/50', 'lat2': '47/50', 'lat3': '2/50', 'lat4': '2/50', 'lat5': '4/50', 'lat6': '3/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '31600000', 'log10_steps_15s': '9.368', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '5.949', 'nonzeros': '1_359', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '0', 'out_of_time': '12', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '5', 'sweep_back': '1', 'sweep_log10_30s': '7.34', 'w1_log10_5s': '7.20', 'w1_status': 'open', 'w2_log10_5s': '7.28', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
mention FAMILIES.md: …| [`1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA`](1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA/README.md) | open | Spaghetti | - | F11 |  |…
mention SPAGHETTI_CROSSINGS.md: …| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | 826 / 42488 / 30744 | 296 / 15643 / 13079 | 104 / 127 / 43 | 2^4 | 2^13 |…
mention followup/frontier-window.md: …1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA, 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---,…
mention followup/write-only-test.md: …| 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA | leftward | 16 | 0.000 | 0.0000 (343) | chaotic two-sided bouncer, short runs |…
mention followup/contract-sat.md: …| 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA | left | none with up to 13 classes | none, same settings |…
mention followup/return-shape.md: …| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | over time at every setting; nonterminal limit (30,000) at (1, 3, 2) |…
mention followup/token-grammar.md: …| 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA | 131 | 2 | 129 |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
