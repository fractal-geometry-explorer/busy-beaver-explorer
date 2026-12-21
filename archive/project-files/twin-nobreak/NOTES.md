# Step-for-step twin pairs: NoBreak (9 Dec 2026)

Pairs: (1) 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC / 1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---;
(2) 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD / 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB.

- Lean (kernel, `lean/Detector.lean` in each first machine's folder; patch merge-train/incoming/twin-nobreak-detectors.patch):
  NoBreak <-> detector never halts (pair 1: 1RB---_0RC1RA_1RD1RG_1LE0LF_1RB0LD_0RE0LC_0RE---;
  pair 2: 1RB1RE_1LC---_1RA1LD_1RG0LA_0LC1RF_---1RD_---0RC). Pair 1: NoBreak <-> neither machine halts.
  Pair 2: NoBreak <-> neither halts and no B_B_1 split.
- So NoBreak is not a reduction; it contains both halting questions. Nothing to port to busycoq.
- regaccel runs of the detectors (1500 s): pair 1 (K=8 mirror) 10^54, pair 2 (K=6, renamed 8-row copy) 10^7585. Outputs here.
- back.py: backward reasoning from break patterns, no refutation within depth ~40.
- post.c: random finite tapes, lockstep to first break, then run the survivor: survivor runs on 10^6 steps in ~30% of cases,
  so no local post-break link.
- Linking the pair would need a non-local argument; proving NoBreak = deciding both machines.
