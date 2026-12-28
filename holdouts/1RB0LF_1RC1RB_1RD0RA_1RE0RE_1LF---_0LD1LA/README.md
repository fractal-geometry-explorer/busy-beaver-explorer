# 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA

bbchallenge id 139893. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 1RC | 1RB |
| C | 1RD | 0RA |
| D | 1RE | 0RE |
| E | 1LF | --- |
| F | 0LD | 1LA |

## What it does

**Tape**: blocks of ones separated by single zeros. **Sample point**: C on a 0 at the right end (rare deep sweeps).
At step 9,704,124 the block lengths begin `3 19 3x2 7 3x2 15 11 3 27 3x3 11 23 3 7 ...` (`7` = 1^7 0, `3x2` = two
blocks 1^3 0). Each sweep rewrites the blocks by local rules (Lean shift rules in `lean/Rules.lean`), like a 1D
cellular automaton; the space-time picture shows Sierpinski-like triangles. Tape length 4,852 / 15,028 / 47,528 at
10^7 / 10^8 / 10^9 steps (about 1.5 sqrt t). Deep sweeps to the right end come in clusters about 3.1x apart.

**Twin**: at all 42 right-end C0 events in 10^9 steps the tape is identical to that of
1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF at its 42 events, at 1.5 times the step count (observed, `c/tok.c`).

**Halting**: E on a 1 is the only halt; E comes only from D moving right, and D from C on a 0 (moving right) or F on
a 0 (moving left, which leaves a 0 under E). So it halts iff `C> 0 0 1` or `C> 0 1 1` occurs (`halt_shape0`,
`halt_shape1`). C reads a 0 only at the right end (42 times in 10^9 steps), with blank to its right.

## Status

Open. The partner 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF halts (a Lean theorem since 23 December 2026, with
compiled evaluation): its list program fails at list step 245,194,932, and its first break is its own halt on `D> 1`,
6,630,055,723 steps after the tape of that list state. There this machine stands on the same tape in D (`sim_at_D`),
writes 0 and goes on (`break_one`). Two steps later it is tied to the partner again, started in E on the break tape
with two cells changed (`lean/AfterBreak.lean`), and that run of the partner is again a run of the Pascal list
program, from a crossing state with a far part of 184,168,204 letters (section "After the break" below). So this
machine's question is now: does the list program fail again from that state, and which break follows. It does not fail in the next
68,159,128,812 list steps (ten more epochs). A deterministic model that reproduces those epochs says it fails next at a zone
of about 10^20 letters, that this machine goes on there too, and that the same 86 epochs then repeat without a halt
(section "The near-end orbit after the break"; heuristic, not a proof).

- **Lean, kernel** (`lean/Rules.lean`, from `py/rules.py`): `b_run`, `a_right`, `b_right`, `a_left`, `f_left`,
  `d_left`, `halt_shape0`, `halt_shape1`, `halt_after_shape`. `lean/Blank.lean`: no halt in 10^7 steps.
- **Trusted**: no halt in 10^9 steps; near-miss counts (`c/nbhd.c`); identical right-end tapes with the twin.
- **Heuristic**: growth and deep-sweep spacing.

## Notes for later

- Done (9 December 2026): the simulation relation with 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF up to the first
  break, and the list hypothesis rules out breaks (see "Tied to ... in Lean" below).
- Both need an invariant saying C never reads a 0 inside the tape: e.g. that the zeros stay single and C is only
  entered from B on a 0 at the right end.

## Reproduce

```sh
gcc -O2 -o tok holdouts/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/c/tok.c && ./tok 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA 1000000000 C 0 R 0 1000 0 | cut -d'|' -f2 | md5sum
./tok 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF 1000000000 C 0 R 0 1000 0 | cut -d'|' -f2 | md5sum   # same hash
gcc -O2 -o nbhd holdouts/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/c/nbhd.c && ./nbhd 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA 1000000000 C 0
python3 holdouts/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/py/rules.py > holdouts/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/lean/Rules.lean
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 18, history 1 up to width 18, history 2 up to width 16, history 3 up to width 16, LRU history up to width 3 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..9; n = 10 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: C with 0 under the head, 1 two right.


<!-- wiki-family 2026-12-03 -->
## The six list orbits of the Wiki clusters (3 December 2026)

Every machine of the two Wiki clusters (the Pascal table `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` and its slow twin table `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF`, each
started in several states) follows the Pascal machine's list program `astep` (`lean/End.lean` there) from one of
six starts. `holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/startlist.cpp` is that machine's bit-parallel `c/bitlist.cpp` with the start as a parameter; it
matches the byte version state for state for 20,000 list steps from each start (`verify`), and `tmfind`/`tmcheck` run
the plain table from blank tape and check that the configuration of every list state occurs in the run, in order:

| table, start state | holdout | first right turn (step) | list start `EO W none p` | list states matched (machine steps) |
|---|---|---:|---|---:|
| Pascal, A | `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` | 12 | `b a`, 1 | 44,873 (10^9) |
| Pascal, C (mirror) | `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` | 26 | `b a b a`, 1 | 44,920 (10^9) |
| Pascal, D (mirror) | `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` | 46 | `b a b a a a`, 0 | 42,477 (10^9) |
| Pascal, E | `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | 48 | `b a b a a a`, 1 | 45,969 (10^9) |
| Pascal, F | `1RB1RA_1RC0RF_0RD---_1LE1LF_1LF1LE_1RA0LD` (halts) | 11 | `b a`, 0 | the list program fails after 5,127 states ("even bounce blocked by far part", step 17,619,323); the machine halts at 17,825,053 |
| twin, A | `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` | 14 | `b a`, 1 (= Pascal A) | 33,878 (10^9) |
| twin, B | `1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD` | 29 | `b a b a`, 1 (= Pascal C) | 33,839 (10^9) |
| twin, C (mirror) | `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD` | 28 | `b a b a`, 0 (its own) | 37,666 (10^9) |
| twin, E | `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA` | 60 | `b a b a a a`, 1 (= Pascal E) | 32,425 (10^9) |
| twin, F | `1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE` | 11 | `b a`, 0 (= Pascal F) until list state 5,127; then a new start | 5,127, then from step 26,845,278 another 28,672 (10^9) |

(The twin table's run is compared in its state E, which `Twin.lean`'s `Sim` pairs with the Pascal machine's E on an
identical tape.) So the Wiki's "same behaviour from every start state" (and DeepMind's "E1 sibling" labels) is
literally true at the level of the list program, but it is **not an equivalence**: the six list orbits are different.
`hashes` over the first 3·10^5 list states of the six starts (`A`, `C`, `D`, `E`, `baba:0`, the twin-F restart) finds
no state in common between any two. Each machine is its own run of the same list program, and one non-halting
argument covers the cluster only if it is an invariant closed under `astep` that contains all six starts.
(`Twin.lean`'s `sim_step` is about the tables, not the start, so each twin-table machine follows its Pascal partner
up to the first *break*; only for start A is it proved, `NoBreak.lean`, that the list hypothesis rules out breaks.)

This machine is the twin table started in E; its right turns are the list states of the Pascal E (that is 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF's list orbit) orbit (observed). If that list program never fails, the Pascal partner never halts; this machine could still halt at a break, which the same list hypothesis rules out (`lean/NoBreakE.lean`, 9 December 2026).

## Tied to 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF in Lean (9 December 2026)

Both tables are the two Pascal tables (this one the slow twin 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF, the partner
1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF) with the same renaming A→C, B→D, C→E, D→F, E→A, F→B, so both are their
table started in the table's state E. The slow twin's `Twin.lean`, `NoBreak.lean` and `Joint.lean` (written for the start
in A) are ported to this start; all kernel-checked, axioms `propext`, `Classical.choice`, `Quot.sound` only:

* `lean/TwinE.lean`: `Sim` pairs this machine (M) with the partner (P, its `Machine.lean` copied into `lean/P58953/`).
  The two differ only in a leftward run over 1s: P walks left in F one cell a step, M carries a hole (a 0) left in
  D, E, F, three steps a cell. `sim_step`: one step of P is one or three steps of M, unless P stands in D with a 1 in
  one of the two cells ahead (a **break**). `sim_or_break`, `not_halts_of_noBreak`, `break_of_halts`.
* `lean/JointE.lean`: `halts_or_iff_break`, M halts or P halts **iff** P's run reaches a break (no assumption). At a
  break they part ways: on `D> 1` P halts and M goes on, on `D> 0 1` M halts one step later and P goes on.
* `lean/NoBreakE.lean`: `lean/P58953/watch/` is P's list reduction (its `Pascal.lean` ... `Start.lean`) re-checked by
  `py/port_watchE.py` for a watched P whose seventh state G halts exactly at a break. `not_halts_of_arun`: if the
  Pascal list program `arun` never fails from `EO [b, a, b, a, a, a] none 1` (step 48), **neither** machine halts.
* `lean/TwinOdd.lean`: `halts_of_odd`, a right turn in A at a frozen block `1^(2k+1)` followed by `0 1 1` halts (the
  partner halts already on `1^(2k+1) 0 1`). The k bounces are rows of Pascal's triangle mod 2 (`TwinBounce.lean`,
  Lucas' closed form); the last sweep breaks on `D> 1`, M writes 0 and its E halts on the next 1. With `0 1 0` it may
  run on (observed on random zones). So inside a growing phase the halt is a parity condition on the frozen blocks
  and the cells after them, not a condition on the binary digits of the zone.

So the two holdouts are one open statement (the list program never fails) for non-halting; "M halts iff P halts" is
not proved (a break halts exactly one of them).

## After the break (23 December 2026)

What this machine does after the partner's halt, in three steps. "P" is the partner
1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF, "M" this machine.

**1. M is tied to P again, in Lean (kernel, `lean/AfterBreak.lean`).** The break is `D> 1 0` (checked on the raw
tape: the cell after the 1 is 0). `after_break_one`: from `D> 1 0` M makes two steps and stands in F on the break tape
with `1 0` replaced by `0 1`; P's state E on that same tape is paired with it (`Sim.same`). Call that configuration of
P d*. `sim_or_break_from` is `sim_or_break` from any tied pair, and `not_halts_after_break`: if P's run from d* never
reaches a break, M does not halt. On `D> 1 1` M would have halted at once (`after_break_one_one`). Since `Sim` holds
from d* on, everything in `TwinE.lean` applies again: M halts only at the next break of P's run from d*, and only if
that break is `D> 0 1` or `D> 1 1`; on `D> 1 0` the same hand-over repeats.

**2. P's run from d* is a run of the list program again (trusted computation, `c/after_break.cpp`).** Raw tapes, no
acceleration: P from d* and M from the break have identical configurations at the left end in 14 of 14 passes
(about 7.4·10^8 steps of P a pass). P's first right turn after d*, 736,672,901 steps on, is the list state
`T2` (a crossing) with |N| = 23, |O| = 184,168,204, p = 0, |s| = 5, r = 1, and the literal list step (`lit::astep`,
`c/after_break_chk.cpp`) from that state gives the tapes of the raw run's right turns after 2, 3 and 4 list steps
(4 of 4 saved turns agree; the turn after 1 list step is an `EO` state, not saved). So the zone that blocked the
partner (184,168,219 letters) is now the far part of an ordinary crossing.

**3. The list program run on from that state (trusted computation, the partner's `c/jump.cpp`, longrun job
`1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA-pascal-jump-after-break`).** List steps are counted from the state of
step 2 (list step 0). No failure in 68,159,128,812 list steps (26 December 2026, 00:42 UTC; the job is stopped there and
can be resumed from its checkpoint). E reads the last 1 at list
step 1 (during the first crossing), at 185,003,301 and 185,003,306 (zone 323,126,920 letters), at 509,553,102 (zone
566,897,526 letters, nearest letters `1010001010100010`, the same sixteen as at the partner's fatal moment), at
1,078,946,255 (zone 994,571,072 letters), at 2,077,961,796 and 2,077,961,801 (zone 1,744,945,614 letters), at
3,830,829,112 (zone 3,061,570,954 letters), at 6,906,239,165 (zone 5,371,584,676 letters, nearest letters
`1010010001000000`), at 12,302,257,006 (zone 9,424,702,576 letters, nearest letters
`1010001010100010`), at 21,769,512,775 (zone 16,535,819,950 letters, nearest letters
`1010100000101000`), at 38,380,083,372 and 38,380,083,378 (zone
29,012,424,717 letters, nearest letters `1010001010100100`) and at 67,523,496,345 (zone 50,902,798,785 letters, nearest letters
`101000000`); each time the next crossing starts without a failure. At 38,380,083,378 E
reads the last 1 during a crossing (near part 22 letters), as at list step 1 and nowhere between, and the first turn
after it has no witness; at 67,523,496,345 the same happens again (near part 9 letters). The run goes on without a failure. The epochs are
again about 1.75 times apart. The block size matters for speed: `LB=14` is about 3.7 times faster than `LB=12` at a
zone of 6·10^8 letters and gives the byte-identical state (compared after 10^6 list steps); the job ran with `LB=12`
to list step 9.7·10^8, then `LB=14`, and `LB=15` from 1.9·10^9, about 18.5 hours on one core for the five epochs.

On 24 December `c/jump.cpp` was made about ten times faster at this size (it keeps the packed far part from one
block to the next instead of rebuilding the zone twice per block, its passes use all four cores, the window scans go
eight words at a time, and two parts that were quadratic in the block size are transforms now). The states are the
same: from list step 3,889,599,896 the old and the new build give the byte-identical checkpoint after 2·10^6 steps,
from list step 0 after 2·10^8 steps (a whole crossing, a plain phase and three of the events above), and the exact
side-by-side test of `jump.cpp` passes from three starts. The job runs the new build from list step 3,951,278,498
(four threads, `LB=15`, and `LB=16 LB2=15` from the plain phase of the sixth epoch on). `jump.cpp lr` writes its
checkpoint in parts of 384 MB with a checksum over all of them, because project storage takes no file over 512 MB.
The sixth epoch (list steps 3.83·10^9 to 6.91·10^9) took under 4 hours,
the last 3·10^9 steps of it under 3 hours with the new build. The seventh took about 5 hours of running.
On 25 December the same jump was applied once more inside the window
(`LBI`; `LB=18 LB2=18 LBI=10` from list step 1.41·10^10 on), about three times faster again (about 41 million list steps a
minute instead of 13), checked in the same way: the byte-identical checkpoint after 2·10^8 steps from list step 0 and after 3·10^6 steps from 13,914,306,040.
The eighth epoch took about 5 hours, its last 7.7·10^9 steps about 3 hours with this build. The ninth
(`LB=19 LB2=19 LBI=11`) took about 5.7 hours of running. The program
now holds the list about twice in memory at the turn of an epoch, instead of five times or more. The tenth crossing is
the second one with a blank near end (after the first), which the nested blocks did not cover yet. For it `c/jump.cpp` got
them there too, a third level (`LBM`), and small scans that no longer enter a parallel region: about 270 million list
steps a minute (`LB=22 LB2=22 LBM=16 LBI=10`, from list step 3.99·10^10 on), checked as before (byte-identical after
2·10^8 steps from list step 0, and at the real size). The tenth epoch took
about 3.7 hours of running, with a peak of about 13 GB of memory; its checkpoint has about 6 GB. The next epoch would not fit
in the 15 GB of these machines without further changes.
A failure would be recorded with its list state (`fail.bin`) and then needs the raw replay to see which break
follows.

Not done: the list states after the break are not derived in Lean (step 2 is a computation on one tape), and nothing
bounds when the list program fails next.

```sh
cd holdouts/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/c
g++ -O3 -o after_break after_break.cpp && g++ -O3 -o after_break_chk after_break_chk.cpp
./after_break CK 14 S        # CK: the partner's list state of step 245,194,932; about 20 minutes, 1 GB
./after_break_chk S0.bin S1.bin S2.bin S3.bin
```

### The near-end orbit after the break (26 December 2026, heuristic)

The README of `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` ("The near end runs on its own") follows only the letters nearest
the head from epoch end to epoch end (`c/nearend.cpp` there). It now takes the table and its right-turn state as options
(`TABLE`, `TURN`), so that after a failure of the list program this machine's own table runs on. Started from this machine's
first list states (the run it shares with the partner, exact until the zone has 1,500 letters):

- It finds the partner's failure at a zone of 10^8.2 letters. With the partner's table the run halts there; with this
  table it goes on and is a list state again.
- After that, the order, the kind and the 16 nearest letters of **13 of 13** recorded events of the exact run (list step 185,003,301 to
  67,523,496,345) are reproduced (`py/after_break_orbit.py`, 7 seconds). The event at list step 1 falls inside the
  stretch where the model runs the plain table, and is not compared.
- **The next failures** come at zones of about 10^20 letters ("F reaches the blank end inside a crossing", second bounce) and
  10^24.4 letters ("even bounce blocked by the far part", fifth bounce, the partner's fatal kind). Both times this machine
  goes on and is a list state again.
- **The orbit repeats with period 86 epochs**, those two failures included: the start of an epoch equals the start 86
  epochs later on its nearest 2,250 letters. In 3,000 epochs from the exact zone at list step
  509,553,102 (69 failures) there is no halt, and none in 1,000 epochs from the machine's own start (23 failures).

The same comes out with 1,500, 2,500 and 5,000 letters kept, 4 and 8 far parts, several seeds, and from the exact zones at list steps
185,003,306 and 509,553,102 (`FROM`) as starts. (The 3,000 epochs are one run with 2,500 letters; the run with 5,000 letters reached
epoch 2,457 and the one from 185,003,306 epoch 2,187 before their time limits, with the same outcome.)

**Why the last two epoch ends of the exact run differ.** At 38,380,083,378 and 67,523,496,345 E reads the last 1 during a crossing,
so the next crossing starts with a blank near end. This is nothing new in the run, only a rarer class of near ends: it happens
at 15 of the 86 epochs of the cycle, often two or three in a row (here the next epoch is a third). Which
class comes is decided by the letters nearest the head at the epoch end before: cutting those to 16 to 512 letters and
putting random clean letters behind them leaves the events of the epoch unchanged in 86 of 87 epochs, in two thirds of them already with
128 letters or fewer. The failure at 10^20 letters is of this class (it needs a blank near end during a crossing) and 16 letters
decide it; the one at 10^24.4 letters follows an ordinary epoch end, and 24 letters decide it.

What this rests on: that the traces of the far part near the head die out within an epoch is observed (far parts are random clean
words and agree), not proved, and the far parts the machine builds are not random. The next failure is far beyond any run of the
list program (the exact run was stopped at a zone of 5·10^10 letters), so a longer exact run cannot meet it.

```sh
cd holdouts/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA
g++ -O2 -fopenmp -o nearend ../1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/c/nearend.cpp
python3 py/after_break_orbit.py ./nearend
START=E TABLE=1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA TURN=A HF=40000 ./nearend orbit 1000 2500 1500 4   # about a minute
```

## No halt in the first 10^15 steps, in Lean (27 December 2026)

`lean/LongRun15.lean` (`blank_runs_1e15`, by `native_decide`), with the jumping engine for the list program that is
explained in the README of `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`.
This machine follows its partner `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`, slowed down, as long as no break comes. The run is made for the watched partner, whose table halts at a break, so the 10^15 steps also show that no break comes in them. The first break does come, at list step 245,194,932, so this way of running cannot be carried on for ever here.
`lean/LongRun.lean` holds the link (`runs_of_far`) and a shorter run of 10^12 steps.  The engine files are kept once, in
that folder, and copied for this machine's table when they are checked:

```sh
python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA
python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA long
```

## Pages

- [`pages/holdouts/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/explainer.html`](../../pages/holdouts/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/explainer.html)
- [`pages/holdouts/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/proof-status.html`](../../pages/holdouts/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/lean/check.sh
```

## One bounce is one row of Pascal's triangle mod 2, in Lean (`lean/TwinBounce.lean`)

Generated by `tools/cafit/twinport.py` (6 December 2026). This table is the table of the slow Pascal twin
[1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF](../1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/README.md), states renamed (or read in a mirror), started in another state (`is_map`, checked on all
twelve entries). The twin's `Bounce.lean` proves from the table alone that one bounce turns the zone, a word of the
4-cell letters `u = 1110`, `v = 1111`, into `tmap ws`, the next row of Pascal's triangle mod 2; it is copied unchanged
into `lean/P121862/`, and `TwinBounce.lean` carries `bounce` and `bounces` over. This is the linear rule the CA fit
found in the bell (`holdouts/recent-proofs/followup/ca-fits.md`). Kernel only; the inner wall, the frozen blocks and
the right end, where a halt would come from, are not covered.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD`](../1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD/README.md): rename A→D, B→E, C→F, D→C, E→A, F→B and exchange left and right; it is this table started in state E, in a mirror
- [`1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF`](../1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/README.md): rename A→E, B→F, C→A, D→B, E→C, F→D; it is this table started in state C
- [`1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD`](../1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD/README.md): rename A→D, B→E, C→F, D→A, E→B, F→C; it is this table started in state D
- [`1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE`](../1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE/README.md): rename A→F, B→A, C→B, D→C, E→D, F→E; it is this table started in state B

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`](../1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/README.md): 4,986,200 configurations, the last at step 10,000,000 here and step 6,657,506 there

<!-- end of related machines -->
