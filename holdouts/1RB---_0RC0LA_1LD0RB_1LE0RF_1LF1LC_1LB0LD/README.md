# 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 19442.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 0RC | 0LA |
| C | 1LD | 0RB |
| D | 1LE | 0RF |
| E | 1LF | 1LC |
| F | 1LB | 0LD |

## Status

**Open; decoded (9 December 2026).** A bouncer whose "chaotic wall" is a **binary counter in Manchester code**: one
sweep of the head is one count (four sweeps carry one digit), proved in Lean for every block length and every carry
length (`lean/Counter.lean`, `counter_step`). The old block that the wall "eats" is the counter's run of zero digits;
it shrinks by one word each time the counter doubles. A halt can only come from the rare *top events*, when a carry
runs off the counter's last digit; the next one in the real run comes after about 10^893 steps.


## Decided upstream (17 December 2026): never halts

[busycoq pull request 157](https://github.com/ccz181078/busycoq/pull/157) (sennemmi; merged 18 December 2026 and consolidated as `verify/SOBC157.v`, `TM59.nonhalt`, rebuilt here at b99f327, closed, coqchk OK) proves `nonhalt : ~ halts tm c0` in `verify/M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.v` (1,798 lines).
Compiled here on 17 December 2026 (Coq 8.20.1, BB6 1db1e73, 21 s, closed under the global context; coqchk OK, 1 s). It abstracts the tape as a form: a left word, one of four control letters and a right word over bits; an invariant `Inv` on forms is closed under the machine (`closure`: every form in `Inv` steps to another form in `Inv`), and the blank tape reaches such a form. The file header says it was translated from the author's Lean 4 proof, with the one classical case split made constructive.

## What it does

Each time the head, in state F, is at the left end of the tape, the tape reads (`py/view.py`, block view)

    F>0 (110111)^n (110)^4  [wall: 15-25 short runs]  (011111)^m  [fixed tail of about 40 cells]

The head sweeps from the left end across the block `(110111)^n` into the *wall*, a stretch of short runs of the
same 6-cell word with defects (`1^8 0 1^5 (011)^2 ...`), rewrites it and comes back; `n` grows by one every two
rounds (521 at 7.4·10^7 steps, 10,521 at 1.8·10^9, 34,521 at 1.9·10^10). Behind the wall a second long block
`(011111)^m` (a rotation of the same word) is worn down extremely slowly by the wall: m = 1461, 1459, 1458, 1457,
1456, 1455 at 7·10^7, 1.7·10^8, 4·10^8, 1.2·10^9, 2.6·10^9, 1.9·10^10 steps, with ±1 back-and-forth. The wall
never repeats exactly (33,482 different walls in the rounds of the first 5·10^9 steps), so it is not a finite-state
wall.

This block `m` was itself the growing block before: until 6.9·10^7 steps the tape read `F>0 (110111)^n (1)^11 ...`
with n growing to about 1,465, and then the wall jumped to the left end, the old growing block became the block
behind the wall, and a new growing block started. So the machine is a bouncer whose wall slowly eats the previous
block; when `(011111)^m` is gone (at this pace, after an enormous time) the wall will meet the fixed tail. The
wall's dynamics looks chaotic and nothing is known about where it leads.

(The paragraph above is the first look of 5 December; the decode below replaces its last sentence.)

## Decode (9 December 2026): a Manchester binary counter

**Representation.** Cut the tape into 3-cell units `P = 111` and `Q = 110`. At every return of the head to the left
end (state F on the blank cell at the left end of the visited tape) the visited tape is a word over `P` and `Q`
(checked at every such moment of the first 2·10^10 steps), and it reads

    F>0  Q (PQ)^n  λ  D  T

* `Q (PQ)^n` is the growing block (the `(110111)^n` above);
* `λ` is a low part of two or three units, one of `QQ`, `PPQ`, `QP`, `PPP`, which cycle in four sweeps;
* `D` are the digits of a binary counter, least significant first, in **Manchester code**: digit 1 is `QP = 110111`,
  digit 0 is `PQ = 111110` (the same word as the block, shifted by one unit). The "old block" `(011111)^m` of the first
  look is a run of `m` zero digits of `D`: it gets one word shorter each time the counter's value doubles (1461 to 1455
  is six doublings between 7·10^7 and 1.9·10^10 steps), and the "wall that never repeats" is the counter's value;
* `T` is the *top*, a short word that is not Manchester (`1100 (PQ)^7 11100` and then `111` in the current phase).

**Rules** (`lean/Counter.lean`, proved by the kernel for every `n`, every `k` and every tape `R` beyond):

| rule | before (after the head `F>0`) | after | steps |
|---|---|---|---|
| S0 (`s0`) | `Q (PQ)^n QQ R` | `Q (PQ)^n PPQ R` | 16n + 21 |
| S1 (`s1`) | `Q (PQ)^n PPQ R` | `Q (PQ)^(n+1) QP R` | 16n + 41 |
| S2 (`s2`) | `Q (PQ)^n QP R` | `Q (PQ)^n PPP R` | 16n + 21 |
| S3 (`s3`) | `Q (PQ)^n PPP (QP)^k PQ R` | `Q (PQ)^(n+1) QQ (PQ)^k QP R` | 16n + 61 + 16k |

Chained, `counter_step`: from `F>0 Q (PQ)^n QQ enc(d)` with `d` = `k` ones, a zero, then anything, four sweeps and
64n + 176 + 16k steps lead to `F>0 Q (PQ)^(n+2) QQ enc(d + 1)`: the counter goes up by one and the block grows by two
words. How the machine does it: the right pass (states B, C) reads the tape in 2-cell pairs, `11 -> 10` and
`10 -> 00` (it crosses the block and the digits 1 as words `111011`, 10 steps each), and turns at the first pair that
starts with a 0, which is the first digit 0; the left pass (F on a 1, then D, E) rewrites every `100010` as `111110`,
6 steps a word. The two passes are three cells out of phase over the carried digits, which turns each of them from 1
into 0; over the block the phases agree and it is rebuilt one unit further left.

**Checked against the run** (`c/counter.c`): from sweep 2,958 (6.94·10^7 steps) to sweep 73,541 (2·10^10 steps), all
70,584 returns to the left end follow S0-S3 exactly, block, low part, counter value and the rest of the tape, with the
counter going from 0 to 17,646 and `n` from 0 to 35,291.

**Phases: what happens at the top.** The rules need a digit 0 somewhere in `D`. When all digits are 1 the carry runs
into the top `T` (a *top event*). Two kinds were seen: either the top absorbs the carry and the visited tape grows by 3
to 6 cells on the right (sweeps 908 of the run, and every 128 sweeps in phase 1 a carry into the top of its 5-digit
counter), or the sweep turns into a long inner bouncer over the whole growing block (3.5·10^7 steps at sweep 2,956)
that **rebuilds the growing block into zero digits** of a new, much wider counter (the "wall jumped to the left end"
of the first look). The run so far:

* sweeps 1-13: a small counter at the right end of the tape; at sweep 13 it fills up and is rebuilt;
* phase 1, sweeps 14-2,956: a counter of about 5 Manchester digits under a top of several units; 22 carries into the
  top (the one at sweep 908 extends the tape), then at sweep 2,956 the rebuild;
* phase 2, from sweep 2,957 (6.94·10^7 steps): tape `F>0 (PQ)^1471 1100 (PQ)^7 11100 111`, the counter has 1,471 zero
  digits under the top. It is still counting.

The same tape with 1471 replaced by a small `m` (`m` = 0, 1, 2, run directly with `c/phase.c`) behaves the same way with all times scaled by 2^m: a carry into the top at sweep 3,069·2^m, the rebuild at
sweep 11,261·2^m (10^9 steps for m = 0), after which a phase-3 tape `(PQ)^N S (PQ)^(7 or 8) 1100 1^12` starts with
`N` = 5,630·2^m and a short word `S` (`111000`, `110001`, `11001011` for m = 0, 1, 2). Extrapolated to m = 1471:
the next top event of the real run is at sweep about 10^446.3, that is about 10^893.5 steps, the rebuild at about
10^894.6 steps, and phase 3's counter has about 10^446.6 digits. So the phases grow like a tower of 2s.

**Halting condition.** The only undefined transition is A on a 1. A is entered only from B on a 1 (`0LA`), and B on a
1 after A has just written a 1 to its left halts; tracing back, **the machine halts exactly when F reads a 0 with
`11` to its left** (`F0: 1LB`, `B1: 0LA`, `A1`: halt). In the counter regime this never happens: every sweep is
one of S0-S3 (kernel) and ends in the same form. So a halt can only come from a top event. About 45 top events have
been seen (the run's phases 0 and 1, and the phase-2 and phase-3 analogues above), none halts, and in the real run
the next one is after about 10^893 steps.

**What is open.** A rule for the top events (how a carry into `T` rewrites it, and the rebuild as a function of `n`
and `T`), which would give a `halts_iff` (halts iff some top event produces `11 F>0`) and the tower map of phases;
and a reason why no top event halts.

## Results

- `py/view.py` (with `c/blocks.c`, `c/gaps.c`) prints the views of the run quoted above; `python3 py/view.py 2e10 4000` is the block view at the left end.
- Lean (`lean/Blank.lean`): no halt in 10^7 steps; C (`tools/c/triage.c`): none in 10^9.
- Lean (`lean/Counter.lean`, kernel only): the four sweep rules `s0`-`s3` and the counter step `counter_step` (see
  the decode). `bash lean/check.sh` prints ALL CHECKED.
- C (`c/counter.c`): every return to the left end from sweep 2,958 to 73,541 (2·10^10 steps) follows the rules:
  `gcc -O2 -o counter c/counter.c && ./counter 20000000000 2958`.
- Next step: the rule of the top events (carry into the top word, and the rebuild of the block into zero digits).

## First look

Growth class **fixed/sqrt** (left: sqrt, exponent 0.58; right: fixed,
exponent 0.063). After 1,000,000,000 steps: 54,647 cells visited (41,298 left of the
start, 22 right), 36,972 ones.

- left, step 970,481,411: `E>0 1 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 `
- left, step 986,158,421: `E>0 1 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 0 1^5 `

## Pages

- [`pages/holdouts/1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD/explainer.html`](../../pages/holdouts/1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD/explainer.html)
- [`pages/holdouts/1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD/proof-status.html`](../../pages/holdouts/1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---`](../1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---/README.md): rename A→F, B→E, C→A, D→B, E→C, F→D and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---`](../1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---/README.md): rename A→F, B→D, C→E, D→A, E→B, F→C and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
