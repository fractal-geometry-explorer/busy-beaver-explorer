# 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---

bbchallenge id 70273. One of the six-state holdouts whose halting from blank tape is open. It is a counter whose overflows come four times further apart each time, in epochs.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 1RC | 0RB |
| C | 1LA | 1LE |
| D | 1LC | 0LA |
| E | 1LF | 0RD |
| F | 0LB | --- |

## Status

Open. Lean (`lean/`): a token model that covers every case (`Tokens.lean`): **the machine halts if and only if the token
run reaches a frame in which the head, moving left, meets two gaps 1 in a row** (`halts_iff`, `mstep_none_iff`); the laws
that let it jump exponentially far (`Jumps.lean`); a checked simulator built on them, with no halt in 2^99 steps by the
kernel and in 2^1593 steps by `native_decide` (`FastRun.lean`); a faster one that keeps the digits as one binary number, with
**no halt in 2^100000 steps** by `native_decide` (`Binary.lean`, `BinaryRunBig.lean`); and **a halt needs an unsafe list of gaps**: from a stage
start with a safe list the machine cannot halt before the next stage start (`safe`, `unsafe_of_halt` in `Safe.lean`; "Stages"
below). C (`c/stage.cpp`): no halt in 2^1,746,030 steps, and every list after stage 13 (2^186 steps) is safe. The overflow
and epoch laws below are measured, not proved.

## Token model

A frame is the tape when A reads a 0: gaps on the left (gap g = g cells 0, then a 1), n ones right of the head, then
blocks (block b = a 0, then b ones). A block `1^(2d+1)` is a digit d. One trip of the head applies `d e r -> 0^d (e+1) r`
to the word on the right, whatever is on the left, so 2^d trips merge `d e` into `d+e+1` (`trips_merge`). On the left
only the number of trips counts:

- `store`: n ≥ 1: a new gap n - 1, then n = 0;
- `turn`: n = 0: the head walks left into the gaps, uses up the gaps 2 on its way (each adds 3 to n), and takes the first
  other gap down by 3 (n + 3);
- `count_up`: from n = 3N, 2^N trips take the first gap down by 3 and n up to 3N + 3;
- `count_down`: from n = 3N + 3, 2^N trips push a gap 2 and take n down to 3N.

**Where it could halt.** Gaps that are 2 mod 3 are used up exactly. A gap that ends at 1 with another gap 1 behind it is
the halting pattern. Each time the digits are used up (99 times in 2^2160 steps) one gap that is 0 mod 3 is made at the
near end; in the run it moves one gap further out at a time and has always disappeared long before the far end, where the last
gap is 1 or 7 at those times.

**Stages** (`c/stage.cpp`; checked against `py/tokens.py` on the first 52 lists, 2^2,329 steps).
Its single rules on the number T below are proved in Lean (`cstep_sound` in `lean/Binary.lean`); the law from one list to the
next is not. A stage
starts when the digits are used up: right of the head are n ones and one last block `1^(2+2W)`. The next trip turns that block
into W digits 0. Read the digits as a binary number T of W bits: a digit d is a 1 followed by d zeros, and the digit next to
the head is the lowest. Then one trip is T - 1, and T starts at 2^W - 1. So

- `clear` with 3N ones subtracts 2^N, an overflow at the far end with `A>0 1^(3a+2)` subtracts 2^(a+1) and gives
  `1^(3a+8)`, and every block that the head leaves on its way through the odd gap adds new low bits to T, so W grows;
- the stage ends when T has no 2^N left. Then the bits of T that are left are read off as the new gaps: from one set bit to the
  next, D places lower, the gap is 3 D - 1, and the lowest set bit p leaves 3 p ones. At the far end the gap is 3 D + 1.

This is the law from one list to the next: a new far gap 1 or 7, a new run 5^k (overflows subtract every second bit), two gaps
`2 2` or `2 8`, then the old list as far as the odd gap did not touch it, and a rewritten near end. A stage costs about as much
time as the list is long, whatever its number of steps, 2^W.

**Safe lists** (`lean/Safe.lean`, proved). Read the gaps from the far end with the automaton below. A stage start is *safe* if
the far gap is 1 mod 6, all others are 2 mod 3, n is a positive multiple of 3 and the automaton ends in the state 6, which it
never leaves; for n = 0 the nearest gap, which is changed first, does not count. (Both conditions matter: with far gap 4 the
list 4 5 5 2 5 (far end first) with n = 3 halts, though its other gaps lead to state 6.) From a safe stage start the machine cannot halt before the next
stage start. The proof is a closed set of tapes: two finite automata, 167 and 43 states, read the two sides of the head, and
5,999 triples (state, left, right) contain the safe starts, allow no halt and are left only by a stage start
(`lean/SafeCert.lean`, made by `py/safe.py` in 10 seconds, checked by the kernel). So a halt needs a later stage start whose list is
not safe (`unsafe_of_halt`), and one later than step 2^1456 (`halt_needs_unsafe_native`).

**The odd gap as an automaton** (`py/oddgap.py`, measured; the safe state is proved above). The way of the odd gap through the list can be
followed without the digits (`walk`; it halts on the same 371 of 3,000 random lists as the token rules). Whether it can halt
depends on the part of the list it has not reached only through the state of an automaton with 9 states, which reads the
gaps from the far end mod 6. One state is safe: whatever gaps follow, up to four of them tested exhaustively, there is no
halt, and none of 3,000 longer random lists through it halted. In the real run

- every list since the 27th time the digits were used up (2^216 steps; checked to the 103rd, 2^2371 steps) passes through
  the safe state, so its odd gap cannot halt;
- the odd gap got through 151 gaps once (of 237, at the 43rd time) and otherwise through at most 59, of lists of up to
  1,177 gaps;
- most of a list is still there the next time: a run of gaps 5 and two other gaps are added at the far end, and only the near
  end is rewritten. A stretch that leads from every state to the safe one protects all later lists for as long as it stays in.

So a halt would need the odd gap to eat through all these stretches first. That is not excluded: the runs of gaps 5 alone do
not stop it, and how many stretches there are goes up and down (between 1 and 6 from the 37th to the 89th time).

**Seven states for the odd gap** (`c/oddgap.cpp`, `py/changed_list.py`, 27 December 2026; tested, not proved). On its way
from the near end to the far end the odd gap meets each gap only as E (2 mod 6) or O (5 mod 6). Write it b = 3 q + r:
R0, R1 for r = 0 and F0, F1 for r = 1, with q even or odd. B0, B1 are F0, F1 one step of 3 later; in N the next gap becomes
the odd gap, one larger.

| state | after E | after O |
|---|---|---|
| R0 | F0 | F1 |
| R1 | R0 | R1 |
| F0 | N | B1 |
| F1 | stops | B0 |
| B0 | B1 | N |
| B1 | B0 | stops |
| N | R1 | R0 |

The machine halts when the odd gap comes to the far gap in F0 or F1. The rule gave the place where the odd gap stops in all of
11,979 stages (`oddgap walk 12000`). What it says about a proof:

- *A run 5^k* takes R0, F1, B0, N round a cycle of length 4, so only k mod 4 counts. With the two gaps `2 2` or `2 8` behind the
  run, one state of the cycle in four stops. In 11,949 new runs the four remainders of k came 2978, 3100, 2968 and 2903 times,
  and nothing in the stage law singles one of them out.
- *The form of the lists is not enough.* Take the real list of stage 50 and make five of its runs 5^k longer, by 5 to 15
  gaps each, so that k mod 5 (0, 2 or 3 in every new run) stays as it was, and the width fits. The machine halts from that tape
  after 1,486,435 steps, run cell by cell. The same works at stages 22 (two runs), 36 (three) and 70 (six). At the other
  stages from 14 to 80 no such choice makes the odd gap halt, because it stops at the near end. So "every list of this form is
  harmless" is false, and a proof has to use the exact lengths that occur in the run from blank tape.
- *How far the machine is from it.* Each stage adds one piece `5^k 2 2` or `5^k 2 8` at the far end and wears pieces off the
  near end, mostly none. From stage 6,400 on at least 2,966 pieces were always untouched. If the remainders of k are random, the
  odd gap gets through so many with chance (3/4)^2966, about 10^-370. A crossing of a giant run of k gaps wears off about
  2.5 k gaps in all, not only those the odd gap met.

**How far the odd gap gets** (`c/stage run`, 13,002 stages). Most trips cross fewer than six runs of gaps. The longest ones cross
one giant run 5^k and make a run of about 5^(2.5 k) in doing so: stages 756 (makes 5^12663), 1778 (31833), 4298 (79593) and 10014
(199365). Between the place where the odd gap ends and the first safe place, counted from the far end, there were always at
least 20 gaps since stage 20, and since stage 64 at least 38% of the list.

## What it does

**Overflows.** An overflow is a time when A is at the left end with the tape `A>0 1^n 0 w` (3 steps after a time
with `A>1 1^(n-3) 0 w`). Within an epoch n goes up by 6 per overflow and the gaps follow

```
D(next) = 4 D + 36
```

except at the overflows where w changes shape (corrections 72, -108, 48, -12 in the epoch from step 488,707;
`py/overflows.py`). So the gaps grow by a factor 4: 3,670,004, 14,680,052, 58,720,256, ... 3,758,096,372 steps.

**The counter.** Between overflows the cells left of the head are `1 0^(3a+2) 1 0^(3b+2) 1 ...` (gaps of 0s, lengths
2 mod 3) and the head's excursions follow the ruler pattern 2, 4, 2, 6, ... cells on both sides: the left block
`1^n` is converted into these gaps and back during one count.

**Marker and epochs.** w is a word of blocks `1^(odd)` separated by single 0s. In an epoch most of it is fixed and one
place moves right through a run of single 1s (digits 0), one per overflow or so:
`... 1^9 0 1 0 1^3 ...`, `... 1^11 0 1^3 ...`, `... 1^11 0 1 0 1^3 ...`, `... 1^11 0 1 0 1^5 ...`, `... 1^5 0 1^3 ...` (steps 5.4·10^6 to
1.25·10^9). When it reaches the `1^2` at the right end, the epoch ends: at step 24,579 the left block falls from
`1^27` to `1^23`, at step 488,707 from `1^41` to `1^20`, at step 7,842,487,335 from `1^86` to `1^77`, and w is
rewritten (longer). Unlike 1RB0RC_1LC0RE the block does not fall back to a few cells: each epoch starts near the
scale the last one reached, and no overflow follows the one at step 7.84·10^9 in the first 8·10^9 steps.

**Halting.** Only F1 halts; F is entered only from E0 (`1LF`), 16 times in 10^8 steps (12 at the left end, 4 in the
0s left of the solid block), always with a 0 to the left, so F reads 0.

## How far it was run

Stage program (`c/stage run 90`): 2^1,746,030 steps, 21,556 stages, 879,460 gaps, no halt; the last unsafe list is the one of
stage 13, at 2^186 steps.

Token simulator (`py/tokens.py run`): 2^2160 steps in 50 seconds, 2^2694 steps in the longest run; at step 4.48·10^258 its
tape, head and state are those of the independent chain2x run below (`py/tokens.py chain2x`). The same method checked in
Lean: 2^1593 steps, and with the digits as one binary number 2^100000 steps (`lean/check_big.sh`, 3 minutes; the first
2^20000 are part of `check.sh`). C cell by cell (`tools/c/tmrun.c`): 2·10^10 steps (the overflows to n = 86 and the epoch change at
7.84·10^9).

## Open questions

- Whether every list from stage 14 on is safe; then the machine never halts. Enough would be that the odd gap never comes to
  the first safe place of a list. The law from one list to the next is known ("Stages"), but the odd gap can cross giant runs
  of gaps 5, so no bound on its way is known.
- The stage law as a theorem; `Jumps.lean` has the laws for single gaps.
- The overflow law `n -> n + 6`, `D -> 4D + 36` and the epoch change as theorems; both should follow from the jump laws.

## Earlier approaches

- Run-length frame map (`py/frames.py`, `lean/Pieces.lean`, `lean/Cases.lean`, `lean/Frames.lean`): frames
  are the two sides of the head as lists of runs; 310 cases, each proved by a symbolic run for all parameters
  and all lists, so the frame map is sound (`rlNext_sound`); the run from blank tape reaches its first frame and
  the first 100,000 frames exist (`native_decide`). Open: that the table is defined on every frame the machine reaches.
  That needs an invariant of the run lists closed under the table; `NGramClosure` in `bbtools.listframe` (n-grams
  of runs, lengths cut at 4) did not close for 1RB0RC_1LC0RE with n = 3 (the over-approximation reaches a frame
  that halts) and ran out of time with n = 4.
- Frame maps with scalar parameters (the method of 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC) do not close here:
  `py/shapes.py 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB--- 10000000 7` finds 617,359 distinct tape shapes at head turns in 10^7 steps, growing tenfold
  per decade (32 for that machine). A proof needs frames with a list parameter (the counter's digit word), and
  Lean pieces that act on the word by induction.

## First look

Growth class **fixed/fixed** (left: fixed, exponent 0.04; right: fixed,
exponent 0.0). After 1,000,000,000 steps: 134 cells visited (125 left of the
start, 8 right), 51 ones.

## Pages

- [`pages/holdouts/1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---/explainer.html`](../../pages/holdouts/1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---/explainer.html)
- [`pages/holdouts/1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---/proof-status.html`](../../pages/holdouts/1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---/lean/check.sh
holdouts/1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---/lean/check_big.sh      # 2^100000 steps, 3 minutes
cd holdouts/1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---
g++ -O2 -o stage c/stage.cpp && ./stage run 60
diff <(python3 py/stages.py 40) <(./stage lists 40)   # the token simulator gives the same lists
python3 py/safe.py lean/SafeCert.lean                 # makes the same file again
g++ -O2 -std=c++17 -o oddgap c/oddgap.cpp && ./oddgap walk 12000      # 35 s
./oddgap change 50 | python3 py/changed_list.py       # the changed list halts
```

## chain2x run (10 December 2026)

The split-tape engine `tools/py/chain2/chain2x.cpp`, run exactly on its mirror image (`--mirror`) from blank tape, reaches 4.48·10^258 steps without a halt (110-minute run; the longest earlier run reached 2·10^10 steps (plain C simulation)). Its event tapes equal plain C simulation up to about 10^10 steps. See `tools/py/chain2/screen_f08_so/README.md`.
