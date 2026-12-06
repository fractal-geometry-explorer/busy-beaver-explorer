# The counter, run toward the end of its reserve

Work item 18 of the 5 December leads list. The question was what happens when the counter of
1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB uses up its reserve `(011)^k`: does the machine halt there, or does a new
regime start?

**Short answer.** That event has already happened six times, all in the first 1.1·10^6 steps. It is an *era
change*. One carry runs to the left end of the tape. If it arrives there with the wrong parity, the machine halts.
Otherwise the whole block of ones becomes the next era's reserve, and a new era starts with a block of length 1.
The present era ends at about 10^49 turns, about 10^99 steps, too far for an exact run. The counter's digits are
pseudo-random, so the engine below cannot compress the run. Instead I ran the same counter with its reserve cut
short, so that it reaches the end soon. Of 48 such runs that reached their event, 19 halted there and 29 started a new era.

**Update, 6 December 2026.** The counter's arithmetic is now known and proved in Lean: see `../runout/README.md`.
The word is a binary counter of `011` (0) and `111` (1) blocks, each a two-state transducer, and the present era
is that counter with 540 bits started at 0. Its bit model reproduces all 48 finished cut-reserve runs below to
the turn and settles the 5 unfinished ones (20 halts in 53). Exact outcomes for reserve sizes 0 to 213 give 47%
halts, not the one in three suggested below.

## The turn

At every turnaround at the right end the tape is

    W 1^N C> 0 0 ...

The word `W` ends with a 0 at a cell that stays fixed for the whole era. A *turn* goes from one turnaround to the
next. The head runs left across the ones (`run_left`, proved in `lean/Rules.lean`) and rewrites the right part of
`W`, sometimes reaching far back (a carry). It then crosses the ones again, moving a hole `00` to the right (`hole`,
proved), and turns around. Each turn adds 3 to `N`. It changes `W` only through `N mod 6`, and every other turn
leaves `W` alone. Its step count is `(8/3)·N` plus a part that depends on `W` alone.

`W` read in 3-cell blocks is a word over `a = 110` and `b = 111`. On its left is the fixed part
`abbabbaabbbb a^14 b`, then the reserve `a^k`, then the counter. The counter's right end changes at every turn. A
turn reaches back past block `j` about once every `1.234^j` turns.

## Tools

| file | what it does |
|---|---|
| `engine.py` | Counter-level engine. `run(k, suffix, phase)` runs turns until one would read left of the last `k` blocks. It is memoized on the hash-consed suffix and built from `run(k-1)` plus the turns that reach block `k`. Each turn is simulated cell by cell at two short block lengths. That gives the exact step count as a linear function of `N`, and an assertion checks that the result does not depend on `N`. |
| `validate.py` | Engine against direct simulation (`dumps.txt`, from `dump.c`): tape, step count and `N` agree exactly at turns 2,000, 4,000 and 8,000. |
| `growth.py`, `growth.json` | The engine from turn 1,000 until the counter reaches 118 blocks back: 1.6·10^21 steps, in about 20 minutes. Records turns, steps, `N` and the reserve each time the reach grows. (The same run reached 4.6·10^22 steps at 120 blocks.) |
| `fastturn.c` | Turn-level direct simulator that keeps the block of ones short (cut by 6 when longer than 48) and keeps the true `N` and step count beside it. Runs about 500,000 turns a second and matches the direct run exactly at turns 2,000 to 8,000. It reports every event (the end of `W` moves) and every halt, and can dump the tape. An option re-expands the block to its true length before an event. |
| `early.c` | Lists the era changes of the real run (`N` drops back and `b` moves). |
| `mkcut.py` | Cut-reserve starting tapes. It runs the real counter (engine) until it first reaches `k` blocks, then shortens the reserve to `r` units, leaving the counter and the fixed part as they are. |
| `blockcheck.py` | Reruns the turns before an event at block lengths `n`, `n+6`, `n+600` and `n+6000`, to check that the outcome does not depend on the block length. |
| `cutsummary.py`, `cut_results.json` | Outcome of every cut-reserve run. |

Lean: `../lean/LeftEnd.lean` proves what happens at the left end (below).

## Why the engine cannot reach the end

The engine is exact. Its memo, however, grows like the square root of the number of turns: 120,000 entries at 100
blocks (1.6·10^19 steps), 380,000 at 110, and 970,000 at 120 (4.6·10^22 steps). The words at the times the reach
grows look random, for example

    aaaababbababbabbbabbabbbbbabbbbbabbbbbabbababababbabbbaabaababbabbbababaababababbbabbbbbbbbbbbabba

so the counter visits ever new suffixes. Racheline's analysis on the bbchallenge wiki calls it a "shift-overflow
counter, but the counting is chaotic". An exact run to the end of the reserve would need its arithmetic, which
nobody has.

**Growth.** Fitting `log10(turns)` against the reserve over the 47 times the reserve shrank in `growth.json` gives
a factor of 1.2335 per unit (slope −0.0912). The reserve reaches 0 at about 10^47.1 turns. The counter then also
crosses the `a^14` and the rest of the fixed part, which is about 23 more units in the cut runs. So the era change
comes at about 10^49 turns and `N ≈ 3·10^49`, which is about 4·T² ≈ 10^99 steps. This is consistent with
Racheline's `1.24^530`. The old README's 10^90 counted only the reserve and used a rougher rate.

## What the event is: an era change

`early.c` finds these in the real run (turn = turnaround count):

| turn | step | `N` before | `b` (end of `W`) moves | left end |
|---|---|---|---|---|
| 2 | 12 | 2 | −1 → 2 | −1 |
| 3 | 32 | 1 | 2 → 4 | −2 |
| 6 | 124 | 7 | 4 → 12 | −3 |
| 11 | 360 | 13 | 12 → 26 | −4 |
| 28 | 2,126 | 49 | 26 → 76 | −5 |
| 541 | 1,075,230 | 1,537 | 76 → 1,614 | −6 |

At each one, a carry runs to the left end of the tape and the left end grows by one cell. The whole block of ones
becomes part of `W` as `a^(N/3)`: the reserve of the next era (1,537 → the present reserve of about 512, of which
481 are left at 7·10^6 steps). The block then restarts at length 1. Era lengths in turns are 1, 3, 5, 17 and 513,
and the next is about 10^49. Each era's reserve is a third of the previous era's final `N`. The era after this one
therefore has a reserve of about 10^49 units and lasts about 1.234^(10^49) turns.

A cut-reserve run reproduces this exactly. Run 1 cut the counter at 60 blocks (turn 349,595) to a reserve of 3.
It reached its event 85,683,715 turns later. Re-expanded to the true `N = 258,098,305` just before, the event
turned the whole block into `(0 1^2)^86,032,768`, followed by a new block of length 1.

## What decides it: the left end

The carry's last sweep crosses the leftmost run of ones in states D and A. `lean/LeftEnd.lean` proves both cases
for every length:

- `left_end_odd`, `left_end_odd_halts`: `(11)^n 1 D> 1`, with blank to the left, reaches `F` reading a blank cell
  in `2n+3` steps. That is the halting transition.
- `left_end_even`: `(11)^n D> 1`, with blank to the left, writes a 1 on the blank cell and turns right in `B` in
  `2n+2` steps. The tape grows.

The traces of the halting cut runs end exactly like this: `...0 A> 1^8 0 ...` at the left end, then `D>0` and
`F>0`, two cells left of the old leftmost 1.

## Cut-reserve runs

Each run starts from the real counter at the first time it reaches `k` blocks (k = 50 to 66, turns 3.3·10^4 to
2.0·10^6). The reserve is shortened to `r` units, and `fastturn` runs to the first event, at most 7·10^8 turns
after the cut. Starting tapes that are byte-identical (two values of `k` at the same turn) are counted once.

| reserve kept r | runs | halt | era change | no event within 7·10^8 turns |
|---|---|---|---|---|
| 0 | 10 | 5 | 5 | 0 |
| 4 | 11 | 5 | 5 | 1 |
| 5 | 10 | 2 | 8 | 0 |
| 6 | 11 | 4 | 5 | 2 |
| 7 | 11 | 3 | 6 | 2 |
| all | 53 | 19 | 29 | 5 |

Every halt is at the left end, two cells left of the old leftmost 1, in the turn whose carry first reaches it.
Every era change absorbs the block and restarts it at length 1. The samples are not independent: they all start
from one trajectory of the real counter between turns 3.3·10^4 and 2.0·10^6. Several runs halt within a few
thousand turns of each other (for example turns 268,086,352 to 268,167,254), which suggests they share their top
digits.

The five halts of the first batch (r = 0 and 5) were rerun with `blockcheck.py` at block lengths n, n+6, n+600 and n+6000. All halt in the same turn, at
the same cell, with step counts that differ by exactly the added length. So the halts are not an artefact of
keeping the block short. That is expected: a halt happens in the leftward part of a turn, after `run_left` has
crossed the block, so the block length only shifts the step count. The era changes were likewise checked for the first runs. (An era change absorbs the
whole block, so in the short-block runs it moves `b` by about 44 cells instead of N.)

Caveat: `r = 0` also removes the counter's own leading `a`s and puts its top digit directly against the fixed
part, which ordinary growth may never produce. Runs with `r ≥ 3` reach the fixed part by themselves.

## What this means

- The end of the reserve does not start a new kind of behaviour. It is the seventh era change of the same
  mechanism. It halts or not according to the parity at the left end, which the chaotic counter's state at that
  moment decides.
- In the sampled runs, about one era change in three halts (19 of 48, and 14 of 38 with r ≥ 4). If the real
  counter behaves like these samples, the machine halts at about 10^99 steps with probability around 1/3. Otherwise it halts at a
  later era change, each about 1.23^(previous N/3) turns long, with the same chance each time. That is the
  "probviously halting" verdict of the wiki, and here it is measured, not assumed. (The DeepMind document's
  verdict "probviously non-halting" does not match this.)
- Deciding the machine needs the counter's state at the end of the present era, or a proof that the parity at the
  left end is forced. Neither the engine nor the cut runs give that.

## Reproduce

```sh
cd holdouts/1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB/counter
python3 validate.py                                   # engine = direct simulation
python3 growth.py 118                                 # ~20 min, writes growth.json
gcc -O2 -o early early.c && ./early 20000000          # the six era changes so far
gcc -O2 -o fastturn fastturn.c
mkdir -p /tmp/cut && python3 mkcut.py 51 0 /tmp/cut   # one cut-reserve start
STOPEV=3 ./fastturn /tmp/cut/init_k51_r0.txt 700000000 100000000 60   # halts at turn 10,236,930
./fastturn /tmp/cut/init_k51_r0.txt 10236928 1000000000 60 0 0 48 -1 10236928 /tmp/cut/pre.txt
python3 blockcheck.py /tmp/cut/pre.txt                # same halt at four block lengths
```
