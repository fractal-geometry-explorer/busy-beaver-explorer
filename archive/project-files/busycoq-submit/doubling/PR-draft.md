# Draft upstream PR: Eqv_Doubling (written 5 Dec 2026)

Status: posted upstream by the user on 5 Dec 2026.

Target: ccz181078/busycoq, base `BB6`.
Source: https://github.com/fractal-geometry-explorer/busycoq, branch `claude/project-thread-qeqzdn` (merged into the fork's `BB6` as PR 2). One file: `verify/Eqv_Doubling.v` (505 lines).

Title: Eqv_Doubling: 1RB0RB\_1RC0LE\_1LD1LA\_---0LC\_1RF1LE\_1RA0RA halts iff 1RB1LA\_1LA0RC\_1RD1RC\_1LE0RC\_---0LF\_1LE0LA halts

```text
This adds verify/Eqv_Doubling.v, which proves that two BB(6) holdouts halt
together:

    tmX = 1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA   (bbchallenge 25221)
    tmY = 1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA   (bbchallenge 78424)

    Theorem Doubling.eqv : halts tmX c0 <-> halts tmY c0.

Print Assumptions Doubling.eqv: closed under the global context. Neither
machine is decided; this turns two open holdouts into one question.

Behaviour. At every right turn, tmX's tape is tmY's tape with every block of
1s twice as long. Between turns the runs do not stay in step (tmX makes many
short trips that tmY does not), so there is no local simulation or re-sync
between them. Instead, both round trips are written as one map on lists of
block lengths:

  rd l           a right record.
                 tmY: 0^inf 1^bk 0 ... 0 1^b1 0 1 D> 0^inf
                 tmX: the same with every block doubled, ending 0 1 1 A> 0^inf
  hv l a m q ys  a block being halved.
                 tmY: L 0 1^a A> 0 1^m 0 0 1^(q+1) 0 Rys
                 tmX: L' 0 1^(2a) E> 0 1^(2m+6) 0 0 1^(2q+1) 0 R'ys

From a record, the head skips the trailing blocks of one 1 and halves the
next block. Each round moves one 1 into the block on the left and one past
the gap. If nothing is left, the head sweeps right to a new record. If one 1
is left, it joins the block after the gap and the block on the left is halved
next. The map gets stuck, and both machines halt, when the head runs off the
left end: at a record whose blocks are all 1, or when the last round leaves
one 1 and there is no block on the left.

Proof.
- The 19 step rules (11 for tmY, 8 for tmX) are proved for every value of
  their parameters by execute_with_shift_rule. x_enter needs
  use_shift_rule' (a 6-cell carry across (011)^t).
- The right sweeps over lists of blocks are proved by induction (sweepY,
  sweepX).
- halts_iff from TM.v turns the frame map into halting from blank tape for
  each machine (haltsX_iff, haltsY_iff): each machine halts iff the iterates
  of nxt from rd [3;1] get stuck. tmY reaches rd [3;1] in 21 steps and tmX in
  155, both by execute.
- eqv chains the two.

Check: in verify/, after make, coqc -Q . BusyCoq Eqv_Doubling.v (about 10 s
with Coq 8.20.1). Only Individual62 and its dependencies are needed.

The same statement is also proved in Lean 4, and a Python version of the map
is checked against both machines step by step for their first 30 records.
Both are in holdouts/F10-doubling of
https://github.com/fractal-geometry-explorer/busy-beaver-explorer.
Run for 20,000 records, the map does not get stuck.
```

Notes for whoever opens it:
- The file is self-contained and touches nothing else; it does not need adding to the Makefile (other Eqv_*.v files are not listed there either).
- The commit on the fork carries Co-Authored-By / Claude-Session trailers; drop or keep them as you prefer when opening upstream.
