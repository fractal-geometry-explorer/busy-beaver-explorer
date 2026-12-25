# 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA

bbchallenge id 5088. One of the six-state holdouts whose halting from blank tape is open. It is a binary counter (overflows doubling in time) in epochs.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LE |
| B | 1LC | 0LF |
| C | 1LA | 1RD |
| D | 1LB | 0RD |
| E | 0LC | 0LA |
| F | --- | 1RA |

## Status

Open. Lean (`lean/`): a token model that covers every case (`Tokens.lean`): **the machine halts if and only if the token
run reaches an E frame whose first gap is 1 and whose second gap is not 0** (`halts_iff`, `mstep_none_iff`); the laws
that let it jump exponentially far (`Jumps.lean`); a checked simulator built on them, with no halt in 2^83 steps by the
kernel and in 2^455 steps by `native_decide` (`FastRun.lean`). C++ (`c/tokens.cpp`): no halt in 2^4211 steps. The
overflow and epoch laws below are measured, not proved.

## Token model

A frame is the tape when A reads a 0: gaps on the left (gap g = g cells 0, then a 1), p ones right of the head, then
blocks (block b = a 0, then b ones). The rules (nearest token first, a missing block counts as 1, then 0):

| frame | next frame |
|---|---|
| p ≥ 1 | the p ones become p gaps 0 |
| p = 0, blocks b ≥ 2, x | new gap b - 2, p = 3 + x |
| p = 0, blocks 1, x | E walks back with 4 + x ones behind it |
| E, gaps 0 0 | one block is written, E goes on with 1 one |
| E, gaps 0, g ≥ 1 | the gap falls by 1, p = 0 |
| E, gap 2 | used up, E goes on with 2 ones |
| E, gap g ≥ 3 | the gap falls by 3, p = 1 |
| E, gaps 1, 0 | the 1 is used up, p = k + 1 for k ones behind E |
| E, gap 1, next gap ≥ 1 or none | **halt** |

A block `1^(4d+1)` is a digit d. One trip of the head over the word right of it applies a map that does not depend on
the left (`trip_zero`, `trip_succ`): `d 0 e r -> 0^(2d) (e+1) r` and `d (c+1) s -> 0^(2d+1) (c+1) s'`, where s' is s
after 2^c trips. So 2^d trips merge `d 0 e` into `d+e+1`, and 2^d trips over `d (c+1) s` are 2^c trips over s
(`trips_merge`, `trips_pass`). The left tape counts with them: 2^b trips take the first gap down by 4 and the first digit
from b + 1 to b + 2 (`count_up`), or push a gap 3 and take the digit from b + 2 to b + 1 (`count_down`).

**What the deep run shows.** The word right of the head is used up at about 2^50, 2^86, 2^156, 2^235, 2^458, 2^738,
2^912, 2^1932, 2^3022 and 2^4211 steps. Each time the last block of the tape leaves a block that is 2 mod 4 behind it (2,
then 6, 10, ...), the only blocks that are not digits. When such a block comes to the front an odd number of gaps 0
is pushed and the residues mod 4 of the gaps no longer protect the machine from the halting pattern. In the run every such
event has been harmless. No proof that it stays so is known: a finite set of residues and orders (gaps mod 4 with the last
few tokens on each side) reaches the halting pattern in the over-approximation, and no linear invariant mod 2 exists.

## What it does

**Overflows.** An overflow is a time when E is at the left end of the tape and the tape reads
`E>0 1 0 1^(4n+1) 0 ...` (it comes 10 steps after a time with `E>1 1 0 1^(4n-3) ...`). Within an epoch n goes up by
one per overflow, so the left block grows by 4 cells, and the gaps follow

```
D(n+1) = 2 D(n) + 20
```

except at the overflows where the word to the right changes shape: in the epoch from step 513,974,658 the
correction is 20 at 33 of the 42 overflows up to step 6.4·10^9, and 36, 4, 112, -228, 80, 312, -304, 4 at the others
(`py/overflows.py`).

**Two phases in an epoch.** Write the tape at an overflow as `E>0 1 0 1^(4n+1) 0 w`. At the start of an epoch w
begins with a second block of the same length and a run of `0 1`s: `1^(4n+1) 0 1^(4n+1) (0 1)^r ...`, and each
overflow grows both blocks by 4 and uses up one `0 1` (`1^13 0 1^13 (0 1)^20 ...`, `1^17 0 1^17 (0 1)^19 ...`, from
step 513,975,146). When the run is used up (step 516,857,786: `1^61 0 1^65`) the second block stops at `1^61`, and
from then on each overflow changes w only further right, where a block `1^(4j+1)` grows through another run of
`0 1`s, one `0 1` per overflow (`0 1 0 1 0 1 0 1 0 1^9`, `... 1^13`, `... 1^17` at steps 6.06·10^8, 6.99·10^8,
8.83·10^8), and then a third level. So w is a slowly changing word of higher digits, each level a block walking
through a run of `0 1`s, the structure of a counter of counters.

**Epochs.** At steps 327,783, 378,432,855 and 513,974,658 the left block falls back to `1^5`
(`E>0 1 0 1^5 0 1^5 ...`) and a new epoch starts with a longer word; the width jumped from 238 cells at 10^8
steps to 419 at 10^9.

**Halting.** Only F0 halts; F is entered only from B1 (`0LF`), 11,363,688 times in 10^8 steps, always onto a 1.

## How far it was run

Token simulator (`c/tokens.cpp`, `py/tokens.py`): 2^4211 steps in three minutes; the same simulator checked in Lean:
2^455 steps. C cell by cell (`tools/c/tmrun.c`): 10^10 steps (n = 105 at step 6,419,556,126).

## Open questions

- Whether a block that is 2 mod 4 can come to the front while the gap under it allows the halting pattern (see "What the
  deep run shows"). An invariant would have to describe the word that is left when the right end is used up.
- The overflow law and the epoch change as theorems; both should follow from the jump laws.

## Earlier approaches

- Run-length frame map (`py/frames.py`, `lean/Pieces.lean`, `lean/Cases.lean`, `lean/Frames.lean`): frames
  are the two sides of the head as lists of runs; 165 cases, each proved by a symbolic run for all parameters
  and all lists, so the frame map is sound (`rlNext_sound`); the run from blank tape reaches its first frame and
  the first 100,000 frames exist (`native_decide`). Open: that the table is defined on every frame the machine reaches.
  That needs an invariant of the run lists closed under the table; `NGramClosure` in `bbtools.listframe` (n-grams
  of runs, lengths cut at 4) did not close for 1RB0RC_1LC0RE with n = 3 (the over-approximation reaches a frame
  that halts) and ran out of time with n = 4.
- Frame maps with scalar parameters (the method of 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC) do not close here:
  `py/shapes.py 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA 10000000 7` finds 316,491 distinct tape shapes at head turns in 10^7 steps, growing tenfold
  per decade (32 for that machine). A proof needs frames with a list parameter (the counter's digit word), and
  Lean pieces that act on the word by induction.

## First look

Growth class **fixed/power** (left: power, exponent 0.133; right: fixed,
exponent 0.088). After 1,000,000,000 steps: 420 cells visited (349 left of the
start, 50 right), 244 ones.

- left, step 698,523,614: `E>0 1 0 1^85 0 1^61 0 1 0 1 0 1 0 1 0 1 0 1^13 0 1 0 1 0 1^5 0 1^5 0 1 0 1 0 1^9 0 1 0 1^5 0 1^5 0 1^5 0 1 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^13 0 1^5 0 1^5 0 1 0 1^5 0 1 0 1^5 0 1^9 0 1 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1^5 0 1^5 0 1 0 1 0 1^5 0 1^5 0 1^5 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- left, step 883,072,970: `E>0 1 0 1^89 0 1^61 0 1 0 1 0 1 0 1 0 1 0 1^17 0 1^5 0 1^5 0 1 0 1 0 1^9 0 1 0 1^5 0 1^5 0 1^5 0 1 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^13 0 1^5 0 1^5 0 1 0 1^5 0 1 0 1^5 0 1^9 0 1 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1^5 0 1^5 0 1 0 1 0 1^5 0 1^5 0 1^5 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `

## Pages

- [`pages/holdouts/1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/explainer.html`](../../pages/holdouts/1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/explainer.html)
- [`pages/holdouts/1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/proof-status.html`](../../pages/holdouts/1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/lean/check.sh
```
