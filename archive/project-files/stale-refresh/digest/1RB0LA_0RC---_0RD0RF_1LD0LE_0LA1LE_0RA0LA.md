# 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA

summary: A nearly solid block of 1s with one or two single-cell holes; each round turns the first block into 0 1 pairs, which come back as gliders that push the hole 3 cells left apiece, so the hole jumps around and the width grows like t^(1/3). Accelerated run: no halt in 3.94e21 steps.
family field: hole-wandering solid block  group: G13
verdict: The question is open. Lean proves the full round for a first block of even length (any length, any second block), and no halt in the first 107 steps. Odd first blocks make the sweep run on through the next block; that step is proved (cross), the rest of such a round is not yet written as rules. In 109 steps every round started on blocks separated by single 0s, which is what keeps the one halting pattern (B&gt;0 1 0 0 1, a sweep meeting two 0s) away.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [kernel] The pieces of a round | [kernel] Rounds from an even first block | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 3.94&middot;1021 steps (accelerated run, blocks of 2 and a back symbol) | [trusted] Every round starts on single holes | [trusted] The even rounds follow the formula | [trusted] Odd rounds depend on many blocks | [trusted] A class of round starts that is nearly closed | [heuristic] Growth shape: power/power | [heuristic] No small automaton proof | [heuristic] Why the width grows like t1/3 | [heuristic] The only way to halt | [open] Does it halt from blank tape?
open claim: Not known. The even rounds are proved, and so is the sweep's step through a hole that starts an odd round; the rest of an odd round (gliders crossing the marks, over any number of merged blocks) is not. Single holes with blocks of at least 2 is not an invariant (two 24-cell counterexamples), so a proof needs a finer one.
explainer sections: ['tape', 'round', 'odd', 'growth', 'shape']

external: {"tracker": {"class": "Cubic Mess"}}
levgram: pass=False K=2 depth=10 compression=2.3 family=None depths=[0, 53, 122, 228, 214, 133, 84, 21, 15, 3, 3]
auto-sweep.tsv: {'log10_steps': '16.61', 'macro_steps': '10725000', 'schedule': '2b@0,2b:o@5792000,2b:os@7659000', 'result': 'open', 'prev_deepest_claim_log10': '14.5'}
affine-sweep.tsv: {'K': '2b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '12.97', 'macro': '668000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '1', 'affine_jumps_2': '188', 'log10_steps_2': '12.98', 'macro_2': '674000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '467968', 'log10steps': '7.26', 'candidate_proofs': '994', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2b', 'sample': 'edge', 'macro': '5056512', 'log10steps': '15.65', 'candidate_proofs': '455', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '504', 'N': '7620480', 'left_seg': '2:01', 'right_seg': '1:0', 'real': '0/1', 'flip1': '0/50', 'flip3': '0/50', 'unif': '35/50', 'iid': '6/50', 'markov': '0/50', 'lat1': '6/50', 'lat2': '0/50', 'lat3': '16/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 2,5 never halt (lat1 12%); order: markov never halts but iid does (12%); robust: single and triple flips never halt'}
rleaccel-cpp-sweep.tsv: {'K_15s': '2b', 'macro_15s': '74200000', 'log10_steps_15s': '19.069', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.772', 'nonzeros': '7_800', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '4', 'out_of_time': '8', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '1', 'sweep_log10_30s': '14.84', 'w1_log10_5s': '13.67', 'w1_status': 'open', 'w2_log10_5s': '13.38', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"L": {"side": "L", "q": "E", "M": "", "E": "00", "D1": "11", "q2": "C", "M2": "", "F": "10", "D0": "10", "cnt": 1642733, "nmax": 200}}, "family": "F10"}
mention FAMILIES.md: …| [`1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA`](1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA/README.md) | open | Cubic Mess | - | F10 |  |…
mention followup/pattern-counts.md: …1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA (`E>0 1^2584 0 1^1236`): the halt depends on the block lengths through…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
