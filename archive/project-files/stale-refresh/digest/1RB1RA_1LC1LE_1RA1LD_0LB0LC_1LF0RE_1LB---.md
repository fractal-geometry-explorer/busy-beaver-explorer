# 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---

summary: Open. No halt in 10^11 steps. A block of 1s at the left end grows by four cells per overflow while the gap between overflows doubles, and each overflow moves the place where the word on its right changes about two blocks to the right; the sweep is near the end of the word at 7.3·10^10 steps.
family field: counter in a unary block, sweeping a change through a word  group: G12
verdict: The question is open. Lean proves no halt in the first 107 steps (native_decide); the C simulator finds no halt in the first 1011 steps. What it does. At each overflow the tape reads C&gt;0 1 0 1^(4j+1) 0 W. Since the last restructure, at step 1,354,998, j has grown by one per overflow, 30 times, to 1^125 at step 73,018,175,570, and the gap between overflows has doubled (ratio 2.0000 at the last 15). W has 54 to 56 blocks, and the first block that changes from one overflow to the next has moved from block 0 to block 50. Why it is hard. The sweep should reach the end of W within a few more overflows (a few times 1011 steps); what happens then, a restructure or possibly a halt (state F reading a 1), depends on a rule that has not been worked out.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 1011 steps | [trusted] The overflow configurations of the run | [trusted] The change sweeps through W | [heuristic] A restructure is due soon | [heuristic] No simple arithmetic rule | [open] The restructures, and the question itself | [trusted] Related holdouts
open claim: Not known: the per-overflow rule for W, the restructure rule, and whether the machine halts. A closed tape language that confined the halt to the left edge looked plausible in Python but failed Lean's check, so no edge theorem is claimed.
explainer sections: ['family', 'restructure', 'shape', 'related-machines']

external: {"tracker": {"class": "Shift-overflow counter"}}
levgram: pass=False K=1 depth=62 compression=1.4 family=None depths=[0, 59, 6, 1, 3, 3, 13, 0, 0, 1, 5, 2, 1, 1, 3, 0, 0, 0, 3, 0, 0, 0, 5, 0, 1, 0, 6, 0, 1, 1, 3, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 4, 0, 1, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.859', 'macro_steps': '2620000', 'schedule': '8b3@0,12b3@922000', 'result': 'open', 'prev_deepest_claim_log10': '11.0'}
affine-sweep.tsv: {'K': '2b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.82', 'macro': '1618000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.77', 'macro_2': '1432000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '1245184', 'log10steps': '6.2', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '12893184', 'log10steps': '7.58', 'candidate_proofs': '14', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '277', 'N': '2301870', 'left_seg': '1:0', 'right_seg': '1:1', 'real': '0/1', 'flip1': '0/50', 'flip3': '1/50', 'unif': '41/50', 'iid': '7/50', 'markov': '9/50', 'lat1': '31/50', 'lat2': '26/50', 'lat3': '4/50', 'lat4': '0/50', 'lat5': '2/50', 'lat6': '2/50', 'raw_signals': 'lattice: defects on lattice mod 4 never halt (lat1 62%); gaps: seg 1 (p=1 sea 1): 100% of 38 defect gaps divisible by 2'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '157800000', 'log10_steps_15s': '9.253', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.922', 'nonzeros': '109', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '7', 'out_of_time': '3', 'hung': '2', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '2', 'sweep_back': '1', 'sweep_log10_30s': '7.30', 'w1_log10_5s': '6.93', 'w1_status': 'open', 'w2_log10_5s': '7.12', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "counters on both sides, not linked", "best": {"L": {"side": "L", "q": "C", "M": "01", "E": "0", "D1": "0001", "q2": "E", "M2": "00", "F": "1", "D0": "0000", "cnt": 438448, "nmax": 16}, "R": {"side": "R", "q": "A", "M": "", "E": "00", "D1": "11", "q2": "D", "M2": "", "F": "11", "D0": "01", "
related same_table: 1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---, 1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD, 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF
mention FAMILIES.md: …| [`1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---`](1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/README.md) | open | Shift-overflow counter | T14 (4) | F02 |  |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
