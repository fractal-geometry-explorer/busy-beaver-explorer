# 1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---

bbchallenge id 10681. Group G01. **A Collatz-like map on a list of blocks.** The whole run is two small sweep
transducers on the gap list; halting is reaching one table entry (`lean/Sweeps.lean`, `halts_iff`, kernel only). Decided outside: it never halts (section below).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LA |
| B | 0RC | 1RD |
| C | 0LD | 1RE |
| D | 1LA | 0RF |
| E | 0RD | 0LD |
| F | 1RD | --- |

## Decided upstream (28 December 2026): never halts

busycoq's maintainer proved it directly in the BB6 branch: [`verify/FIBv8Next.v`](https://github.com/ccz181078/busycoq/blob/9400a31/verify/FIBv8Next.v) (commit 9400a31), theorem `TM32.nonhalt`.
Compiled here the same day (Coq 8.20.1 at 9400a31, 1,201 s; only these axioms: PrimInt63/Uint63 (machine integers)). The proof turns the run into rows of numbers and bounds each row by inequalities; the certificates for these inequalities are computed and checked inside Coq. It builds on the proof of 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---, the same table started in another state, from the same commit.
The proof was not read line by line here, and `coqchk` was not run.

The rest of this file is this repository's own work, written while the question was open.

## What it does

Sample the run when the head is in state A at the left end, reading `00 1`. The tape is then a list of blocks:

    X(n)    = A> 00 (10)^n 01
    Y(a, b) = A> 00 1010 (010)^a (10)^b 01            (Y(0, b) = X(b + 2))

and longer lists such as `A> 00 (10)^1529 (010)^1529 00 (10)^4585 (01)^2 00 1`. Two rules are clear:

    X(n), n even   ->  Y(n/2 - 1, 3n/2)
    Y(a, b), a odd ->  X(b + (3a + 11)/2)

so X(n) with n ≡ 0 (mod 4) goes to X((9n + 16)/4). From blank tape: X(400) at step 227,603, Y(199, 600), X(904),
Y(451, 1356), X(2038), Y(1018, 3057), then longer lists. At step 1.36·10¹⁰ the tape is
`A> 00 (10)^863 (010)^19422 00 (10)^58264 (01)^2 00 1`.

X(n) with n odd and Y(a, b) with a even start longer block lists, and so far these have always come back to an X or
Y form. Their rules are not yet written down, so neither the halting condition nor a heuristic is available yet.

Between two such events the tape passes through `A> (10)^2 …`, `A> 0^3 …` and `A> 1^2 …` at the left end within a
few steps; those are not used.

## New rules (second pass)

With X(n) = `A> 00 (10)^n 01`, Y(a, b) = `A> 00 1010 (010)^a (10)^b 01` and
Z(a, b) = `A> 00 1010 (010)^a 00 (10)^b (01)^2 00 1` (head at the left end in state A, tape starting `001`):

| from | next event |
|---|---|
| X(2k) | Y(k − 1, 3k) |
| Y(2i+1, b) | X(b + 3i + 7) |
| X(2k+1) | Z(k, 3k − 2) |
| Z(2i+1, b) | `A> 00 (10)^(3i+5) 00 (10)^(b−1) (01)^5 00 1` |
| Z(2i, 2j) | `A> 00 (10)^(3i+4) (010)^j 00 (10)^(3j+1) (01)^2 00 1` |
| Z(2i, 2j+1) | `A> 00 (10)^(3i+4) (010)^j (10)^(3j+6) 01` |

All checked by direct simulation for every parameter below 40 (3,060 cases, `py/listrules.py 40`). The pattern:
the leftmost segment `(10)^x (010)^y` is rewritten by a 3/2-type rule and its parity decides whether the next
segment is merged into it or a separator `00` stays and the list grows. With a leftmost `(10)^x`, x ≠ 2, the
outcomes are more varied (`(00101)^2 …`, `(0010100)^2 …`); those are the next thing to map.

**Twin.** Mirroring and renaming the states (A→B, B→C, C→D, D→A) gives `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` (group G02): the same
machine started in another state; these rules hold there in mirror image.

The twin's README has the most promising line for both (24 to 27 December 2026): a halt needs one run length to use up
another, and inequalities on three neighbouring groups of runs may be enough to rule that out when constants are ignored.
Not proved.

## What is proved

| level | result | where |
|---|---|---|
| kernel | the halting configurations (F1); no halt in 10⁴ steps | `lean/Blank.lean` (generated) |
| native | no halt in 10⁷ steps | `lean/Blank.lean` |
| native | no halt in the first 10^30,000 steps, by the checked accelerated simulator (5 min) | `lean/RSimLong.lean`, `rsim_long` (`lean/check_big.sh`) |
| trusted | the two rules above hold at every blank-run event where they apply, up to 1.4·10¹⁰ steps (7 cases) | `py/events.py blank 1.4e10` |
| trusted | X(2k+1) → Z, and three Z rules (3,060 cases with the two earlier rules) | `py/listrules.py 40` |
| kernel | the run is the sweep transducer of the fourth pass; it halts iff the frame map reaches F reading 1 | `lean/Sweeps.lean`, `halts_iff` |
| trusted | the transducer on gap lists agrees with direct simulation (every move to 2·10⁷ steps, every event to 9.5·10¹⁰) and finds no bounce to 9·10¹¹ steps | `py/sweeps.py` |

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/lean/check.sh
holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/lean/check_big.sh    # 10^30,000 steps, 5 min
python3 holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/py/events.py blank 1.4e10    # 2 min
```

## Further work

More than a day. The next steps:

- (Done in the fourth pass below: the general rule is a pair of sweep transducers, and halting is a right sweep
  meeting a 0-gap in state F, which first needs a bounce.) Still open: the arithmetic of when a bounce can happen,
  and a heuristic.
- Compare with `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---`, which also has `(100)`/`(010)` blocks and a single-number
  regime with parity-triggered nesting.

## Third pass

**Gap form.** On this tape no two 1s are adjacent, so an event is a word of gaps (the number of 0s between
consecutive 1s), run-length coded: X(n) = `1^(n−1) 2`, Y(a, b) = `1 2^a 1^b 2`. The events from blank tape
(direct simulation, 9.5·10¹⁰ steps) in this form:

    1^399 2 → 1 2^199 1^600 2 → 1^903 2 → 1 2^451 1^1356 2 → 1^2037 2 → 1 2^1018 1^3057 2
    → 1^1528 2^1529 3 1^4584 2 1 2 → 1 2^764 3 1^3055 2^1911 1^8028 2 → 1^1149 2^1528 3 1^15476 2 1 2
    → 1 2^574 1^38843 2 → 1^862 2^19422 3 1^58263 2 1 2 → 1 2^431 3 1^73260 2^43484 1^131745 2

Each event is a short list of runs of gaps 1 and 2 with single 3s as separators; a pass halves a run of 1s into 2s
and multiplies what it pushes on by 3/2 (1018 → 1527, 3057 → 1529 and 4584), and an odd run leaves a 3. This is the
list the six rules of the second pass describe piecewise; the general rule on gap lists is the next step.

The macro simulator `c/msim.c` (a copy of the one in holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---, in
`../1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/`; blocks of 6 cells; checked against the direct simulator at 10⁹ steps by `check_msim.py check`) runs
10¹⁸ steps from blank tape without a halt: `python3 ../1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/py/check_msim.py run 1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD--- 1e18` (2 to 5 minutes).
(The community tracker has it as "a Bell with several counters, growing by about 3/2 or by irregular doubling",
simulated to 3.5·10⁷⁹ with its rules.)

No pushdown certificate with a small DFA exists: the reduction of `bb6-1RB0LF_1RC0LB/c/pds.c` (one side of the tape
exact, the other a DFA, post* saturation) reaches a halt for every DFA with at most 6 states, on either side
(`TM=1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD--- ./pds 6 L`, then `R`; 1.5 minutes each).

## Fourth pass: the general rule (two sweep transducers)

**The rule.** The head sweeps right and left across the tape, and during a sweep it never goes back more than two
cells behind the farthest cell of that sweep. So the run is a transducer: a *frame* is the direction, the state, a
window of at most two cells just behind the head (written, but still open to change), the cells ahead (the input,
head on the first) and the cells behind the window (final for this sweep). One move reads one input cell and either
steps onto the next one, passing the cell that leaves the window behind, or *turns*: the head leaves the window on
the far side and sweeps the other way. The moves are computed from the machine by a bounded run on the window and
the input cell (`py/sweeps.py table`). From blank tape only 12 direction-state-window triples occur, with 22 moves
and 2 halting entries; that is the complete rule.

Read one gap `0^g 1` at a time, the right sweep after a left turn is (`py/sweeps.py gaps`; "writes" are the cells it
leaves behind, left to right):

| state | gap 0 (`11`) | gap 1 | gap 2 | gap 3 |
|---|---|---|---|---|
| E (start of a sweep) | D, writes 0 | F0, 01 | F1, 011 | turns after the three 0s |
| D | F1, 0 | D, 10 | F0, 101 | F1, 1011 |
| F0 | **halt** | F1, 00 | D, 010 | F0, 0101 |
| F1 | **halt** | F1, 10 | D, 110 | F0, 1101 |

(D = D with window `10`, F0/F1 = F with window `00`/`01`, E = E with window `10`.) At the end of the input (blank
tape) the sweep turns. The left walk has a single state, A, with window `00`, `01` or `0`: reading leftwards, a 1
leaves `0` behind, `0 1` leaves `0 1`, and `0 0` ends the walk with a turn into E. This is the walker of the earlier
passes: it merges the 0-gaps of the stack into the gap to their right and stops at the first gap of 2 or more. An
event (head in A at the left end on `001`) is a walk that reaches the left end of the tape; between two events
there are many sweeps, and the six rules of the second pass are compositions of them.

**Halting.** The only halting entries are F reading 1 in a right sweep: in gap terms, a right sweep that meets a
0-gap (two adjacent 1s) in state F0 or F1. `lean/Sweeps.lean` proves `halts_iff`: the machine halts from blank tape if
and only if some iterate of the frame map from the blank frame is such a frame (kernel only, no `native_decide`).

**Where a 0-gap could come from** (read off the table; also tested on 3,000 random small frames). The left walk
never writes two adjacent 1s, and a right sweep that reaches the end of its input leaves nothing ahead. So a 0-gap
reaches the input of a right sweep only after a *bounce*: a right sweep that turns before the end of its input,
which happens when it meets three 0s in a row in states E, D, D (a first gap of 3 or more, or a gap of 4 or more
later on). It turns in D with window `11` and puts a 1 in front of the 1 that ends that gap. The first gap of a
sweep's input is one more than the number of 0-gaps the walk crossed just before the `00` where it stopped, so a
bounce needs `00 111` on the stack at that point. In the run from blank tape, all 317,371 sweeps up to
9·10¹¹ steps start on a gap of 1 (317,357 times) or 2 (13 times), and no input ever has a gap of 0 or
more than 3: there has been no bounce. From arbitrary small frames halts are common (1,249 of 3,000 random frames
within 2,000 moves), and each came after a bounce.

**Simulator.** `py/sweeps.py` runs the transducer on run-length gap lists (each side a list of (gap word, count)),
crossing a whole run of equal words in one move when the states along it repeat. It agrees cell for cell with
direct simulation at every move up to 2·10⁷ steps (`check 2e7`), reproduces every event of the direct
run to 9.5·10¹⁰ steps with its exact step count, and continues in two minutes to 8.6·10¹¹ steps:

    94,612,278,925   1 2^431 3 1^73260 2^43484 1^131745 2
    220,454,624,159  1^649 3 1^73259 2 1^65224 2^65873 3 1^197616 2 1 2
    856,759,653,645  1 2^324 1^55271 3 1^718239 2 1^973 2

It does not jump over whole sweeps, so its cost grows with the number of sweeps (about the square root of the step
count); for very long runs `regaccel.py` remains the tool.

**For checking tools.** A run that halts must first bounce, and the halt is then a right sweep that reaches the new
0-gap in state F. A reported halt can be checked against this: find the bounce and the sweep. The iterated quick
sim (IQS) once reported a false halt for this machine (`holdouts/recent-proofs/followup/iterated-quick-sim.md`); in
the run to 9·10¹¹ steps no bounce occurs.

```sh
python3 holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/py/sweeps.py gaps          # the table on gaps
python3 holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/py/sweeps.py check 2e7     # against direct simulation
python3 holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/py/sweeps.py events 1e12   # 2 minutes
python3 holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/py/sweeps.py lean          # writes lean/Sweeps.lean
```

**Bounces depend on the run lengths, not on the shape.** Started from an event of a shape the run uses, bounces
are common for other lengths. For Y(a, b) = `1 2^a 1^b 2` (`py/sweeps.py ygrid 70 45`, events before the first
bounce, within 3 events) no odd a ≤ 29 bounces (b ≤ 60), and the even a bounce one event later when b is small
against a. The bouncing b are 1, 3, 5, 9, 13, 17, 21, ... and some even b beyond a = 32, and b ≲ a/2 always. In the
run from blank tape b ≈ 3a (Y(199, 600), Y(451, 1356), Y(1018, 3057)). Longer shapes behave alike (e.g.
`1^29 2^33 3 1^7 2 1 2` and `1 2^26 3 1^38 2^14 1^11 2` bounce at once). So no closed set of gap *patterns* can
rule out a bounce: it would have to bound ratios of run lengths, a set of linear inequalities on lists of
unbounded length.

The next step toward the halting question is the arithmetic of the bounce: which stacks get `00 111` at the end of
a walk, in terms of the run lengths of the gap list.

## Pages

- [`pages/holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/explainer.html`](../../pages/holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/explainer.html)
- [`pages/holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/proof-status.html`](../../pages/holdouts/1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`](../1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/README.md): rename A→B, B→C, C→D, D→A, E→E, F→F and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
