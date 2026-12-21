# Draft upstream PR: Eqv_R04 (written 5 Dec 2026)

Status: posted upstream by the user on 5 Dec 2026.
pushed once the push slot is free.

Target: ccz181078/busycoq, base `BB6`.
Source: https://github.com/fractal-geometry-explorer/busycoq, branch `claude/project-thread-h54gws`.
One file: `verify/Eqv_R04.v` (380 lines; a copy is next to this file).

Before opening: `grep -l "1RC1RF_1LD1RA_1LB0LE_1LF1LF\|1LC0RF_1LA0LD_1LE1LC_0RA0LC" verify/*.v` on upstream BB6
should list only Eqv_v2.v (TM769) and Eqv_WordPairs.v (TM85), as on 69c20cb.

## Title

Eqv_R04: 1RB---\_1RC1RF\_1LD1RA\_1LB0LE\_1LF1LF\_0RB0LD halts iff 1RB1RE\_1LC0RF\_1LA0LD\_1LE1LC\_0RA0LC\_1RA--- halts

## Description

```text
This adds verify/Eqv_R04.v, which proves that two BB(6) holdouts halt
together:

    tm  = 1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD   (bbchallenge 83770)
    tm' = 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---   (bbchallenge 175626)

    Theorem R04.eqv : halts tm c0 <-> halts tm' c0.

Print Assumptions R04.eqv: closed under the global context. Neither machine
is decided; this turns two open holdouts into one question. The two
equivalence classes it joins already contain other machines: tm is
equivalent to 1RB1RE_1LC1RF_1LA0LD_1LE1LE_0RA0LC_1RA--- (Eqv_v2.v, TM769)
and tm' to 1RB1RE_1LC1RF_1LA0LD_1LE1RD_0RA0LC_0LA--- (Eqv_WordPairs.v,
TM85), so this merges those two classes.

Behaviour. Both are base-4 counters whose digits sit in a periodic 001
background (the community tracker files both under "Skelet 1-like Class 1").
With the states of tm' renamed F A B C D E -> A B C D E F, the two tables
differ only in C1 (tm: 1RA, tm': 0RA) and E1 (tm: 1LF, tm': 1LD), and both
halt only in A reading 1. On each right sweep, wherever C reads a 1, tm keeps
it and tm' clears it, so tm writes runs like 111111 where tm' writes 101101.
On the way back both restore the same tape, so their tapes are equal at
every return to the left end, although their step counts differ.

Proof.
- The model J runs both machines on one tape with three symbols: 0, 1 and
  a mark (a cell where tm has 1 and tm' has 0). C reading 1 makes a mark. E
  reading a mark: both write 1 and go to F. E reading a plain 1 with a mark
  on its left: tm goes to F, reads the mark's 1, clears it and goes to D;
  tm' goes to D, reads the mark's 0, writes 1, steps left in B onto a 1,
  comes back in F, clears the cell and goes to D. So that is three steps of
  tm' for one of tm. J has eight states: tm's six, "tm in F, tm' in C" and
  "tm in D, tm' in A in the middle of its detour".
- A configuration of J is a state, two finite lists and the head symbol,
  blank beyond the lists. to_config false reads it as a configuration of
  tm (a mark is 1), to_config true as one of tm' (a mark is 0). f is J's
  step. f_spec shows that each step of J is at least one step of each
  machine, and that a stop of J is a halt of both. This is the same shape
  as Eqv_TailWord.v, and halts_iff from TM.v gives
  halts (machine b) c0 <-> iter_halts f cfg0 for both b.
- f_spec needs J to read a mark only where the two machines agree. The
  invariant P is a 3-gram closed position set for J: an abstract
  configuration is the state, the head symbol and the three nearest cells
  on each side, and every 4-cell window of each side, read outward, must be
  in a fixed list (15 windows on the left, 16 on the right). S lists the 243
  abstract configurations reached from J's start. check (one vm_compute)
  shows that S and the window lists are closed under J's step, and that
  J's only stop in S is state 0 reading 1, where both machines halt.
  P_step derives the closure for concrete configurations from it.
- J starts at tm after its first step (the 1 it wrote is a mark, as tm'
  has not written it) and at tm' unchanged.

Check: in verify/, after the core up to Individual62.v,
coqc -Q . BusyCoq Eqv_R04.v takes about 3.5 s with Coq 8.20.1, on both the
BB6 head 69c20cb and 33209bc. coqchk -Q . BusyCoq BusyCoq.Eqv_R04 accepts
it. Changing one entry of S, one transition of tm or one transition of tm'
makes the file fail.

Credits and related work.
- The holdout list and machine ids come from bbchallenge.org.
- The pair was found by a screen that compares whole tapes at returns to
  the left end (fractal-geometry-explorer/busy-beaver-explorer,
  holdouts/REDUCED_EQUIVALENCE_SCREEN.md).
- The invariant is an n-gram Closed Position Set. CPS is Skelet's idea, as
  reverse-engineered by savask. The n-gram variant follows Nathan Fenner's
  description, used in the Coq-BB5 proof (mxdys's Decider_NGramCPS.v); see
  https://wiki.bbchallenge.org/wiki/Closed_Position_Set. Here it is applied to
  the joint three-symbol model rather than to one machine.
- The model and halts_iff layout follows Eqv_TailWord.v and
  Eqv_WordPairs.v on this branch.
- The same statement was first proved in Lean 4 (R04.halts_iff, kernel
  axioms only, holdouts/R04-pair in fractal-geometry-explorer/
  busy-beaver-explorer), with a Python check that runs the model next to
  both machines step by step. This file is an independent Coq version
  with its own invariant (the Lean one uses 3-cell automata, 134 abstract
  configurations).

Disclosure: the proof was found and written with the help of an AI
assistant (Claude) and checked by compiling it as described above.
```

## Notes for you

- If merged, one of 83770 and 175626 drops out of upstream's holdout list (one machine per class); neither becomes decided.
- The commit is authored as "Claude <noreply@anthropic.com>"; amend the author if you want it under your name.
- Deep runs transfer between the two: 175626 has been run to about 10^70,169 steps without a halt (trusted Python accelerator in busy-beaver-explorer), which now also covers 83770 (about 3·10^70,168 steps). Not claimed in the PR because it is not a Coq result.
