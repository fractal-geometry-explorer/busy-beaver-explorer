# 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB

summary: A run of 011 on the left, of 10 on the right and an irregular word between; halts only from A> 01 or 1 F> 1, neither ever approached in 2·10^10 steps.
family field: two-ended counter, (011)^n left / 10 right  group: G11
verdict: The question is open. The machine can halt only from A&gt; 0 1 or 1 F&gt; 1 (both directions proved in Lean); in 20,000,000,000 steps that never happens. In the first 109 steps A never had 0 1 under and after it (its contexts are 0 0 and 1 0), and F reading a 1 never had a 1 on its left (ctxcount M 1e9 F 2 -1: 0 0, 0 1, 1 0). No near misses at all.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [heuristic] Growth shape: exp/exp | [kernel] The halting context | [kernel] Every halt passes through these two | [kernel] Shift rules | [trusted] No halt in the first 20,000,000,000 steps | [trusted] Near misses | [heuristic] Growth | [trusted] Two local laws | [trusted] Runs on the tape | [trusted] No small finite-automata certificate | [heuristic] Same turns as 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---, different middle | [open] Does it halt from blank tape?
open claim: Not known. Neither halting context has ever been approached, which points to a local invariant (A is entered after a write of 0 to its left or right, and the words of the tape keep a 0 after every place A starts on a 0); it is not proved. A windowed closed tape language (bbtools.ctl) with windows up to 7 cells does not exclude the halt.
explainer sections: ['shape', 'ends', 'halt', 'open', 'laws']

external: {"tracker": {"class": "Shift-overflow counter"}, "deepmind": {"kind": "reduction", "path": "Accelerations/M_1RB0LD_0RCHHH_1LD0RF_0LE0RA_0RA1LF_0LA1LB.lean", "how": "Odometer"}}
levgram: pass=False K=1 depth=63 compression=1.0 family=None depths=[0, 0, 22, 49, 0, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 4, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1]
auto-sweep.tsv: {'log10_steps': '8.227', 'macro_steps': '1978000', 'schedule': '8b3@0,12b2@830000,12b2:a@1557000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '5b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '6.91', 'macro': '570000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '6.91', 'macro_2': '568000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '759808', 'log10steps': '5.88', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '4753408', 'log10steps': '7.01', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '208', 'N': '2000000', 'left_seg': '1:0', 'right_seg': '1:0', 'real': '0/1', 'flip1': '3/50', 'flip3': '3/50', 'unif': '36/50', 'iid': '39/50', 'markov': '17/50', 'lat1': '23/50', 'lat2': '2/50', 'lat3': '14/50', 'lat4': '0/50', 'lat5': '1/50', 'lat6': '0/50', 'raw_signals': 'lattice: defects on lattice mod 4,6 never halt (lat1 46%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '6b', 'macro_15s': '26200000', 'log10_steps_15s': '8.722', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '3.62', 'nonzeros': '73', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '5', 'sweep_back': '1', 'sweep_log10_30s': '6.99', 'w1_log10_5s': '7.02', 'w1_status': 'open', 'w2_log10_5s': '7.20', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "one counter", "best": {"R": {"side": "R", "q": "C", "M": "", "E": "0", "D1": "0101", "q2": "D", "M2": "", "F": "1", "D0": "0100", "cnt": 640815, "nmax": 6}}, "family": "F02"}
mention REDUCED_EQUIVALENCE_SCREEN.md: …four new relations among open holdouts. None decides a machine. A fifth, first rated weak (`1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` with `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`), turned out to hold at every turn on follow-up (section below). One of them transfers a much deeper run:…
mention FAMILIES.md: …| [`1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`](1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/README.md) | open | Shift-overflow counter | - | F02 | DeepMind: reduction |…
mention followup/mutation-map.md: …B1 of 1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA--- and D1 of 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB.…
mention LEADS-50(5 Dec): …| 46 | 1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA--- (B1) and 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB (D1) | Each has six open variants on one bulk transition (the most of any): study what the variants share, and whether one parametrized argument covers the family including the original. | Bulk transitions almost always settle a machine when changed (99.8%); these two are the exception, so their hard part d…
commit 2026-12-04 F02/F03: both machines are Collatz-like counters with carry rates 3/2^k (#815)
commit 2026-12-04 F02/F03 pair: same turns at every turn, different middles (#808)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
