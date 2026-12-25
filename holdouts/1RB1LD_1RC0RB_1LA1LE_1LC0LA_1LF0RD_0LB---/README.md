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
kernel and in 2^1593 steps by `native_decide` (`FastRun.lean`). Python (`py/tokens.py`, exact step counts): no halt in
2^2694 steps. The overflow and epoch laws below are measured, not proved.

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

**The odd gap as an automaton** (`py/oddgap.py`, measured, not proved). The way of the odd gap through the list can be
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

Token simulator (`py/tokens.py run`): 2^2160 steps in 50 seconds, 2^2694 steps in the longest run; at step 4.48·10^258 its
tape, head and state are those of the independent chain2x run below (`py/tokens.py chain2x`). The same method checked in
Lean: 2^1593 steps. C cell by cell (`tools/c/tmrun.c`): 2·10^10 steps (the overflows to n = 86 and the epoch change at
7.84·10^9).

## Open questions

- Whether the lists of gaps always pass through the safe state (see "The odd gap as an automaton"). That needs the law by
  which a list follows from the last one.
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
```

## chain2x run (10 December 2026)

The split-tape engine `tools/py/chain2/chain2x.cpp`, run exactly on its mirror image (`--mirror`) from blank tape, reaches 4.48·10^258 steps without a halt (110-minute run; the longest earlier run reached 2·10^10 steps (plain C simulation)). Its event tapes equal plain C simulation up to about 10^10 steps. See `tools/py/chain2/screen_f08_so/README.md`.
