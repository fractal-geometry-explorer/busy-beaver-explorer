# DeepMind's F07/F08 halts (busycoq PRs #81 #82 #84 #93 #88 #91): how they work, and what follows

Thread "Learn DeepMind's F07 halt method", 18 Nov 2026. Sources fetched with `git fetch https://github.com/ccz181078/busycoq refs/pull/N/head`.

## Methods
- #81 1RB---_1RC0LE_1RD1RF_1LB0LB_0RD0LD_0RC0RA: tape at the hub = stack of (BigUint, delimiter) pairs; one hub step = scanStep/backStep
  (Collatz-like, div2 with remainder).  Ported: `stack566.py` halts after 192,574 hub steps (truncation to 24 entries
  every 64 steps, as in the proof), counts ~2^164000.  Only a prefix of the stack is ever read (truncate_sound).
- #82, #84, #93: per-machine run-length fast simulators (FastState with modes MR/ML/MJ/RAW, Digits = list (N*N),
  21-35 macro rule lemmas proved by stepping), run_pow 22 from blank tape (<= 2^22 fast steps).
- #88 (8.86e27 steps), #91 (2.15e114 steps): byte (8-cell) macro tables + rule DAG (hashlife-like) over a "crystal wall".

## Cluster: 9 holdouts = 4 tables of one engine (canon.py)
Under flip + state permutation, each is table T started from state B, C or D on blank tape:
  engine rows A-D: 1RB1RA_1LC0R?_1LD1LB_1RA0LE
- T1 = 1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---: from B 1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA--- (#82), from C
  1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD--- (#93), from D 1RB0LE_1RC1RB_1LD0RE_1LA1LC_1RB0LF_0LC--- (#84).  All claimed halt.
- T2 = 1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LF_0RD---: from B 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC--- (#82), from D
  1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC1LF_0RA--- (#84).  Claimed halt.
- T3 = 1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---: from C 1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD--- (#93).  Claimed halt.
- T4 = 1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0RA---: from B 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---, from C
  1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---, from D 1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---.  OPEN (no claim).
T3 and T4 differ only in F0 (0LB vs 0RA).  F is entered by E1 (0LF) about once per 27,000 steps, always at
`...010110[1]011...`, and F reads 0 there (F1 = halt).  The three starts of a table do not reach a common
configuration in 3e6 steps (merge.c, translation-invariant hashing).

## Our accelerators on the 9 halters
- tools/py/bbtools/rleaccel.py, rsim: ~1e12 steps.  tools/c/rleaccel.cpp: memo arrays sized for K<=6; K=8 gives a
  false "cycle rule repeats forever" on 1RB0RD_1RC0LF_0LA0RB_1RE---_1LB1RA_0LE0LF (memory overrun); K=12 crashes.
- tsim2.py (K-block, nested symbolic rules at turns): 566 to 1e20 steps in 60 s (K=18); others stall ~1e7.
- wsim.py (variable words, nested rules): exact on BB(5) champion and 600 random machines (test/rndw.py); halters
  stall 1e7..1e12.  None reaches a claimed halt.

## T4 engine (18 Nov, thread "hunt new halts")

- PR 93's engine retargeted to T4: tools/coq/t4engine in busy-beaver-explorer (strip.py + patch.py on
  M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RDHHH.v, extracted to OCaml; run/validate drivers).
- Changed rules: every rule ending in CfgJ ends in CfgL with 11 more on the right. Lean proofs of the 4 basic ones:
  holdouts/1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---/lean/T4Rules.lean.
- trySweepMR_a0 T4 forms (simulation, t4/mra1.py): Def(la,lk) -> S(m+3) Def(la,lk-3); S sn Def -> S(m+3) S sn Def(la,lk-3);
  PL n -> S(m+3) Def(n+4,2n-2); S sn PL n -> S(m+3) S sn Def(n+4,2n-2).
- validate agrees: C through 9.7e10 direct steps (no-sweep build), B through 3e10 (sweep build).
- Tapes pass 10^308 cells within minutes of engine time; no halt and no engine gap so far.
- Scratch: /tmp/claude-0/t4 (not durable).

## T4 start B: halt proved in Coq (18 November 2026)

- 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD--- (T4 started in source state B, flipped, permState A→D B→A C→B D→C) halts.
  Engine stops at fast step 261,156 (tape ~2^2410 cells), head F on a 1. The la>=1-guarded engine stops at the same step.
- Coq: H155900.v (in this folder; repo holdouts/1RB0LC_.../coq), `halt : halts tm c0`, Print Assumptions closed,
  Coq 8.18.0, 1989 s. Generator: repo tools/coq/t4engine/proof (mk.py + lem.py), byte-identical output.
- CORRECTION: PR 300 had 1RB0LC_... as start D and 1RB0LE_... as start B; the truth is the reverse (fixed in the next PR).
- Starts C and D (guarded engine, fresh): 256,799 / 278,632 fast steps, cells 2^2626 / 2^2773, no halt; unguarded runs
  reached 378k / 442k with identical tracks. Runs in /home/user/t4runs (go2.sh, ckC2.bin/ckD2.bin).
