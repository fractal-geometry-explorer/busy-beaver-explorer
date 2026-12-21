# 1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD

summary: A bouncer over the period-10 background 0 1^3 0 1^5; the slow left end holds a unary counter (0111)^n that gains one copy at each rare event (n = 22 at 2.3*10^9 steps), fed by gliders and domains coming from the right end. Accelerated run: no halt in 3.42e10 steps.
family field: Glider collider with a unary counter (0111)^n at the slow end  group: G01
verdict: The question is open. The head shuttles out from the right end over the background word 1110111110, which it rewrites in a second phase and back (proved in Lean). It turns back at a defect or passes it depending on the defect's shape, and the excursions follow the ruler sequence of a binary counter whose bits are the defects. At the left end sits a unary counter (0111)^n: n grows by one at each of the rare events at that end (17 events between 3929 and 2.27&middot;109 steps, n from 6 to 22). Between the ends, domains of another pattern grow at the right end and dissolve into gliders that travel left.
claims: [kernel] The halting configurations | [kernel] Where a halt can come from | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 3.42&middot;1010 steps (accelerated run, blocks of 4 and a back symbol) | [kernel] The sweeps over the background | [trusted] A unary counter at the left end | [trusted] Excursions follow a binary ruler sequence | [heuristic] Domains and gliders | [heuristic] Growth shape: exp/sqrt | [trusted] Regular-language deciders tried (F11) | [open] Does it halt from blank tape?
open claim: Not known. Next step: Identify the domain types at the right end and their erosion, the gliders they release, and how a glider increments the counter; then accelerate the run event by event.
explainer sections: ['counter', 'shape']

external: {"tracker": {"class": "Unknown"}}
levgram: pass=False K=4 depth=63 compression=1.1 family=None depths=[0, 0, 4, 1576, 1315, 8, 3, 3, 7, 5, 2, 7, 6, 6, 6, 5, 3, 7, 4, 5, 4, 5, 4, 4, 4, 3, 4, 5, 4, 5, 3, 3, 4, 5, 2, 4, 2, 1, 5, 4, 1, 5, 6, 1, 5, 5, 1, 4, 6, 1, 5, 6, 4, 5, 4, 3, 5, 3, 1, 6, 3, 1, 5, 4]
auto-sweep.tsv: {'log10_steps': '9.01', 'macro_steps': '23476000', 'schedule': '8b@0,10b@9599000,12b@13828000,10b@18492000,10b:s@22855000', 'result': 'open', 'prev_deepest_claim_log10': '9.0'}
affine-sweep.tsv: {'K': '4b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '7.31', 'macro': '1472000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '7.34', 'macro_2': '1568000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '6538240', 'log10steps': '6.82', 'candidate_proofs': '0', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '2', 'sample': 'edge', 'macro': '14858240', 'log10steps': '7.6', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '500', 'N': '7500000', 'left_seg': '1:1', 'right_seg': '1:0', 'real': '0/1', 'flip1': '11/50', 'flip3': '20/50', 'unif': '48/50', 'iid': '40/50', 'markov': '31/50', 'lat1': '44/50', 'lat2': '7/50', 'lat3': '1/50', 'lat4': '0/50', 'lat5': '0/50', 'lat6': '3/50', 'raw_signals': 'lattice: defects on lattice mod 4,5 never halt (lat1 88%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '4b', 'macro_15s': '163400000', 'log10_steps_15s': '9.332', 'status_15s': 'open'}
iqs-sweep.tsv: {'status': 'TIMEOUT', 'loops': '34112', 'sec': '8.0', 'nonzeros': '1_255', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '10', 'out_of_time': '2', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '4', 'sweep_back': '1', 'sweep_log10_30s': '7.88', 'w1_log10_5s': '7.41', 'w1_status': 'open', 'w2_log10_5s': '7.33', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F11"}
mention FAMILIES.md: …| [`1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD`](1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/README.md) | open | Unknown | - | F11 |  |…
commit 2026-12-04 Record test for late translated cyclers; open-holdout sweep (no cycle, 129 deeper runs) (#790)
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
