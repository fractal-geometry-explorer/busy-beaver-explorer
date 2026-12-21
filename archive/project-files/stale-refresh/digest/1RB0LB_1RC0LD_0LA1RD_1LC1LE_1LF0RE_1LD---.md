# 1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---

summary: Two periodic regions, a 26-cell word repeated on the left and a finer pattern on the right, meet at an irregular boundary where the head works in short zig-zags; both grow like the square root of time. Open. Accelerated run: no halt in 6.20e11 steps.
family field: two periodic regions with a working boundary (zig-zag), period 26 on the left  group: G08
verdict: The question is open. Lean proves two of the machine's fast moves and its halting situation (kernel) and no halt in the first 107 steps (native_decide); the C simulator finds no halt in 109 steps. What it does. The tape has two regular parts. On the left a 26-cell word is repeated (w = 1111 000 1 000 1 000 111111 0 1 000), and the number of copies grows by one every few hundred thousand steps late in the run. On the right a finer pattern of short blocks grows too. Between them is an irregular boundary region where the head does its work in zig-zags of 50 to 100 cells; it never sweeps the whole tape in one go. Where a halt would come from. Only F reading a 1 halts, and F is entered from E reading a 0; so 1 0 D&gt;1 halts (halt_D). In the first 2&middot;106 steps D reads a 1 233,188 times, never with 1 0 to its left.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 6.20&middot;1011 steps (accelerated run, blocks of 4 and a back symbol) | [heuristic] Growth shape: sqrt/sqrt | [kernel] Every way to a halt | [kernel] Two fast moves | [kernel] The halting situation | [heuristic] Never close to halting | [heuristic] Two periodic regions | [open] Does it halt from blank tape? | [trusted] Related holdouts
open claim: Not known. The next step is the rule by which the boundary region turns right-hand material into copies of w.
explainer sections: ['regions', 'shape', 'related-machines']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=3 depth=61 compression=2.1 family=None depths=[0, 0, 280, 564, 0, 3, 0, 278, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]
auto-sweep.tsv: {'log10_steps': '9.27', 'macro_steps': '7306000', 'schedule': '4b2@0,8b2@4631000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '6b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.46', 'macro': '1108000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.41', 'macro_2': '966000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '603136', 'log10steps': '5.85', 'candidate_proofs': '50', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '11192320', 'log10steps': '7.33', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '506', 'N': '7681080', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '4/50', 'flip3': '7/50', 'unif': '50/50', 'iid': '50/50', 'markov': '50/50', 'lat1': '50/50', 'lat2': '39/50', 'lat3': '16/50', 'lat4': '33/50', 'lat5': '26/50', 'lat6': '23/50'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '78800000', 'log10_steps_15s': '10.431', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '45127', 'sec': '8.0', 'nonzeros': '524', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '11', 'out_of_time': '1', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '6', 'sweep_back': '1', 'sweep_log10_30s': '7.94', 'w1_log10_5s': '7.54', 'w1_status': 'open', 'w2_log10_5s': '7.58', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F01"}
related same_table: 1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC
mention FAMILIES.md: …| [`1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---`](1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---/README.md) | open | Unknown | T67 (2) | F01 |  |…
mention followup/lap-carry-transducers.md: …| 1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC and 1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD--- | carries grow, longest over 1,200 entries: no |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
