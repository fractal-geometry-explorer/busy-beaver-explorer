# 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA

summary: At the left end the tape is two long blocks of 1s split by one 0; at the right end, a long run of 0s and one long block of 1s. The split point moves erratically. Width ~ t^(1/3). Accelerated run: no halt in 2.81e23 steps.
family field: two long blocks of 1s, regrown from one end  group: G13
verdict: The question is open. Lean proves no halt in the first 107 steps; the C simulator shows none in 109. How the split point moves is not yet understood.
claims: [kernel] The halting configurations | [kernel] No halt in the first 10,000 steps | [native] No halt in the first 107 steps | [trusted] No halt in the first 109 steps | [trusted] No halt in the first 2.81&middot;1023 steps (accelerated run, blocks of 3 and a back symbol) | [trusted] Tape shape | [heuristic] Growth shape: power/power | [heuristic] Growth like t1/3 | [heuristic] How it could halt | [cited] Available in Lean here as a cited axiom: DeepMind's halts-iff map | [open] Does it halt from blank tape?
open claim: Not known. The shapes above hold at the switches printed; how the split point moves, and why D never stands on a 0 just right of a 1, are open.
explainer sections: ['blocks', 'growth', 'shape']

external: {"tracker": {"class": "Cubic Mess", "cryptid": true}, "deepmind": {"kind": "map", "path": "M_1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LFHHH_0LA1LA.lean", "here": "none", "compiled": {"lean": "v4.35.0-rc4", "commit": "3647718", "module": "BusyBeaver.BB6.M_1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LFHHH_0LA1LA", "theorem": "BusyBeaver.M_1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LFHHH_0LA1LA.isHalt_iff_acceleration", "statement": "IsHalt target \u2194 CollatzHalts next start (target = (load_rle_machine% \"1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA\").toBB, blank tape)", "also_high_level": false, "axioms": ["propext", "Classical.choice
families.json: R15 Collatz-like maps and cryptids (parked) {"m": "1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA", "id": 12891, "st": "cryptid", "tc": "Cubic Mess", "old": "F12", "set": "T171", "set_size": 1, "folder": "holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA", "pr": [], "map": false, "dm": "map"}
levgram: pass=False K=1 depth=7 compression=4.8 family=R15 depths=[0, 276, 137, 142, 172, 1, 0, 94]
auto-sweep.tsv: {'log10_steps': '16.355', 'macro_steps': '13057000', 'schedule': '6b2@0', 'result': 'open', 'prev_accel_log10': '23.449', 'prev_deepest_claim_log10': '23.4'}
affine-sweep.tsv: {'K': '3b', 'mode': 'exp', 'affine_rules': '0', 'affine_jumps': '0', 'log10_steps': '12.15', 'macro': '326000', 'status': '-', 'mode_2': 'all', 'affine_rules_2': '0', 'affine_jumps_2': '0', 'log10_steps_2': '12.13', 'macro_2': '320000', 'status_2': '-'}
globcycle-sweep.tsv: {'K': '1', 'sample': 'turn', 'macro': '5866496', 'log10steps': '9.34', 'candidate_proofs': '98', 'verdict': 'open'}
globcycle-sweep.tsv: {'K': '3b', 'sample': 'edge', 'macro': '8078336', 'log10steps': '16.35', 'candidate_proofs': '0', 'verdict': 'open'}
fuzzscreen-sweep.tsv: {'width': '503', 'N': '7590270', 'left_seg': '1:0', 'right_seg': '1:1', 'real': '0/1', 'flip1': '22/50', 'flip3': '48/50', 'unif': '50/50', 'iid': '0/50', 'markov': '0/50', 'lat1': '-', 'lat2': '-', 'lat3': '-', 'lat4': '-', 'lat5': '-', 'lat6': '-', 'raw_signals': 'blocklang: iid and markov block resamples never halt (unif 100%)'}
rleaccel-cpp-sweep.tsv: {'K_15s': '3b', 'macro_15s': '84400000', 'log10_steps_15s': '19.320', 'status_15s': 'open', 'K_240s': '3b', 'macro_240s': '2009400000', 'log10_steps_240s': '23.450', 'status_240s': 'open'}
iqs-sweep.tsv: {'status': 'LIMIT', 'loops': '50000', 'sec': '1.435', 'nonzeros': '8_896', 'omega_rules': '0', 'omega_plus_1_rules': '0', 'classification': 'UNDECIDED'}
token-grammar-sweep.tsv: {'halt_reachable': '12', 'out_of_time': '0', 'hung': '0', 'no_seed': '0', 'closed': '0'}
backwindow-screen.tsv: {'K': '3', 'sweep_back': '1', 'sweep_log10_30s': '14.17', 'w1_log10_5s': '12.44', 'w1_status': 'open', 'w2_log10_5s': '12.67', 'w2_status': 'open'}
one-counter-ctl-sweep.tsv: {'abstractions': '648', 'proved': '0', 'survivors': '0', 'capped': '0'}
busycoq_templates.counters: {"cls": "no counter-carry rule in use", "best": {}, "family": "F12"}
mention FAMILIES.md: …| [`1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA`](1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/README.md) | cryptid | Cubic Mess | - | F12 | DeepMind: map |…
mention followup/warm-history-ngram.md: …| 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA | `CPS_LRU` |…
mention followup/reprobe.md: …| `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` | 10^16.4 | 10^18.4 | 3b |…
mention followup/iterated-quick-sim.md: …| `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` | 10^18.44 (rleaccel_rec.py, K 3, back) | 10^23.45 (K 3, back) |…
commit 2026-12-04 Two carry-screen leads: 1RB0LC_1LC0RE carry waves (halts iff a wave leaves with 2^t-2), 1RB0LD_1RC1RE runs the counter rule of 1RB1RC_1LC1LE (no halt in 10^703 sweeps) (#773)
