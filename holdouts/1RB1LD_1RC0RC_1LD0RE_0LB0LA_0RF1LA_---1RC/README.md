# 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 106785, group G06, family F08 (a counter beside a chaotic edge). A former six-state holdout.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 1RC | 0RC |
| C | 1LD | 0RE |
| D | 0LB | 0LA |
| E | 0RF | 1LA |
| F | --- | 1RC |

## Decided outside: it never halts (28 December 2026)

BGGBacioiuC proved in Coq that this machine never halts: [bb6-106785](https://github.com/BGGBacioiuC/bb6-106785), also [busycoq pull request 169](https://github.com/ccz181078/busycoq/pull/169), merged into the BB6 branch on 29 December 2026.
The pull request is still open on 29 December 2026: not merged and not reviewed by the maintainer.

- **How it goes.** The head makes trips to the right through a stream of words, and it crosses every stream of this kind in the same way. After trip 43,056,149, the 288 cells left of the starting point of a trip come back at trip 650,123,410, and nothing further left is read in between. So this stretch of 607,067,261 trips repeats for ever. Coq checks it in 27 links.
- **Checked here.** Commit `17d9516` compiles with Coq 8.20.1 and its native compiler on busycoq `88c1f48`. Axioms: only Coq's primitive integers and arrays. The main files were
  read and no gap was found. The 28 files of the pull request are identical to the ones built. An own simulation from blank tape reaches the first checkpoint, and the author's C++ replay
  gives all 27 links.
- **Not checked.** `coqchk` was not run, and the long links have no independent implementation.

The rest of this file is this repository's own work, written while the question was open.

## What it does

**An irregular generator feeding a rigidly translated stream.** In the first 10^9 steps the left end of the tape is
last extended at step 731,206. After that, the head bounces between a turning point well inside the tape and the right
end. It zigzags tightly, about 3.6 steps per cell, and a round trip takes about 43,000 steps at 10^8. Between
consecutive arrivals at the right end, the tape beyond a boundary near the turning point is the previous tape shifted
right by exactly 2 cells, unchanged. This held for 436 of 436 round trips (`py/check_translation.py`) between steps 10^8 and 1.2·10^8. So the right
part is a conveyor carrying away what the irregular region on the left (the *generator*) produces.

| step | tape width | rigid stream starts at cell |
|---|---|---|
| 10^6 | 1,105 | 777-808 |
| 10^7 | 3,161 | 1,532-1,572 |
| 10^8 | 9,467 | 3,446-3,531 |
| 10^9 | 30,011 | 11,845-11,890 |

## Where the tape changes

The *generator* is much smaller than it looks. `c/activezone.c` compares the tape at the end of each round trip
with the tape at the end of the previous one. Cells left of the trip's turning point are not visited at all; cells
right of a point z are the previous tape shifted right by exactly two cells. Only the window between the turning
point and z is really rewritten, and it is small:

| steps | trips sampled | window: median | 99th percentile | largest | turning point / tape width |
|---|---|---|---|---|---|
| 1.2·10^4 to 2.3·10^8 | 344 | 30 cells | 455 | 627 | 0.37 |
| 1.6·10^10 to 2·10^10 | 344 | 27 cells | 442 | 952 | 0.41 |

(every 20th trip up to 2·10^10 steps; the largest window in all 3,444 samples is 1,054 cells). So the tape is
three parts: an **archive** left of the turning point, which only the turning point's own moves bring back into
play; a small **active window** at the turning point; and the **stream**, which every trip carries two cells
further right without a change. The turning point drifts right, at about 0.4 of the tape's width, so the archive
keeps growing: when the turning point moves left (by up to a few hundred cells) the window reads the archive it
wrote earlier.

The turning point does not drift smoothly. Between consecutive trips it jumps by tens to hundreds of cells either
way (in the trips of the first 10^9 steps: most often −4, −1, −11, +6, +3 cells, and up to about ±400), with no visible
period in the jumps or in the window widths (`c/activezone.c` with EVERY = 1). Its drift to the right is the
average of these jumps.

What a trip into the stream brings back depends mostly on the cells near the window: at X = 4,500 (steps 10^8 to
4·10^8, about 1,950 trips to the right end), the state the head comes back in is a function of the state it left
in and the 28 cells X−8 .. X+19 for all but one of the 779 different such windows (`c/returns.c`, `py/returns.py`).
With fewer cells it is not (9 of 225 windows of 16 cells come back in two ways).

## No halt in the first 10^14 steps (27 December 2026)

Every trip carries the stream two cells further right without a change (above). `tools/lean/TM/RightMemo.lean` uses this: a cell list for the right part of the tape, with a proved note on
a suffix once a trip has gone through it (what a head that enters it does, for any tape on the other side). Every
later trip crosses the suffix in one move, so the cost of a trip is only what really changes near the turn.
10.1 billion moves then make 10^14 steps. Lean (`native_decide`, compiled): `no_halt_far` in `lean/FarRun.lean`,
from `lean/MemoRun.lean`; the bound was 10^8. A bound, not a step towards a proof.

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC/lean/check_far.sh     # about 10 minutes, 2.2 GB
```

## The stream decoded (25 December 2026)

**The stream is a word of short runs.** As a trip right finds it, the stream (the part right of the window that each
trip carries two cells further) has no `00`: it is a word of runs of one to four 1s, each followed by a single 0. At the 0
in front of each run the head is in one of seven *phases*, state C or E and the cells just behind it, and the phase
decides which runs may come next and what the trip writes:

| phase | run 1 | run 2 | run 3 | run 4 |
|---|---|---|---|---|
| C after `0001` or `1001` | | E after `1100` | C after `1010` | E after `0100` |
| C after `0110` | E after `0100` | | | |
| C after `1010` | E after `0100` (a carry, below) | | | |
| E after `0010` | C after `1001` | | | |
| E after `0100` | | E after `0010` | C after `0110` | E after `1100` |
| E after `1100` | C after `0001` | E after `0010` | C after `0110` | E after `1100` |

So a run of 2 or 3 is always followed by a single 1, and two single 1s never meet. The empty entries are never met.

**Lean** (kernel, `lean/StreamRules.lean`, written by `py/stream_rules.py` with `bbtools.symtm`): all 17 rules, for any
tape left and right. In each one the head starts on the 0 in front of a run and stops when it first reaches the 0 after
it, so it never reads further right. Sixteen look at most eight cells back. The seventeenth, phase C after `1010` with a
run of one 1, runs back left over a stretch `(00111)^j`: `L 0010111 (00111)^j 010 C> 0 1 0 R` reaches
`L 111 (00111)^(j+1) 0100 E> 0 R` in 18j + 40 steps, for every j.

**Checks** (`c/stream_dump.c` with `py/stream.py`): the trip right follows these rules over the whole stream, run by run,
with no other phase, at steps 10^7, 10^8, 10^9 and 3·10^9 (streams of 1,500 to 20,000 cells, 420 to 5,718 runs).

**The right end never changes.** All 51,382 arrivals of the head on new cells at the right end between steps 10^6 and
3·10^9 (two per trip) are the same: state C, and the same last 100 cells for each of the two (`c/right_end.c`). A halt
needs the head to reach new cells in state E or F (lean/Untouched.lean: it can only halt there), so it needs a trip
that arrives at the right end differently.

**The stream pulls every trip into step** (`py/sync.py`). Started at a random cell of the stream in a random state, the
machine halts within 2 cells, turns back within 26 cells, or reaches the right end exactly as the real trip does (same
state, same last 300 cells): 2,000 starts each at steps 10^8, 10^9 and 3·10^9, with no other outcome. (Halts so close to
the start need a state the window cannot hand over there, such as F on a 0.)

**What a halt needs.** By these results a halt needs the stream itself to change: a trip that turns back inside it, or a
stream that has become short. In 3·10^9 steps neither happens; the turning point stays at about 0.4 of the tape's width.
The window that writes the new stream cells is not decoded, so this is not a proof.

## The trip back and the window (26 December 2026)

**The trip back is five word rules.** From the right end to its turning point the trip back reads the tape as words,
right to left, and is in state D each time it first reaches the first cell of the next word. There are five words, proved
in Lean for any tape on either side (`back_*` in `lean/StreamRules.lean`, written by `py/stream_rules.py`):

| word (as it lies on the tape) | rule |
|---|---|
| `1101 0` | `L 1101 D> 0 R` to `L D> 11011 R` |
| `01 1` | `L 01 D> 1 R` to `L D> 010 R` |
| `00011 0`, then `10` | `L 00011 D> 010 R` to `L D> 01010111 R` |
| `110 0` | `L 110 D> 0 R` to `L D> 1101 R` |
| `0001 0`, then `(10101)^j 10101110` | `L 0001 D> 0 (10101)^j 10101110 R` to `L D> 01010 (11010)^j 11010111 R`, for every j |

`py/stream_back.py` (with `c/end_dump.c`) follows the real trip back: at steps 10^7, 10^8, 10^9 and 3·10^9 these rules
carry it over the whole stream and the window, 460 to 9,086 words, and it turns within 11 to 59 cells of the place where
the tape stops fitting them. So the turning point is simply the first place, coming from the right, where the tape is not
a word of the trip back.

**The trip right falls into step soon after the turn.** `py/stream_lock.py` follows the same trips on: after the turn, the
trip right fits the 17 rules of the stream (above) from at most 141 cells right of the turning point to the right end (12
trips between steps 10^8 and 3.2·10^9; mostly within 30 cells). Before that it is out of step, and this short stretch is
the whole of the window.

**The window cannot catch up with the right end.** By `lean/Untouched.lean` the machine halts only on new cells at the
right end, and the stream brings every trip that crosses it into step, so a halt needs the window to eat its way through
the whole stream. From `c/activezone.c` (every trip to 3·10^9 steps, 25,994 trips):

| steps | trips | stream right of the window, smallest | turning point / width, largest |
|---|---|---|---|
| 10^6 to 10^7 | 1,028 | 310 cells | 0.72 |
| 10^7 to 10^8 | 3,153 | 1,596 | 0.50 |
| 10^8 to 10^9 | 10,272 | 5,967 | 0.40 |
| 10^9 to 3·10^9 | 11,238 | 18,152 | 0.40 |

Measured against the right end, the window moves by −1.19 cells per trip on average (standard deviation 6.2, at most +48
in one trip), and since step 10^8 it has never gained more than 109 cells over any stretch of trips. To halt it would have
to gain more than 18,000. Treated as a random walk with this drift and spread, the chance of that is about 10^−490; this is
a heuristic, not a bound. The target recedes: the stream grows with the tape.

**Every way into the stream ends soon** (`py/entry.py`, 26 December 2026). Let the head enter a stream drawn from the
grammar of the phases at any cell, in any state, with nothing known on its left. Followed as a graph of fronts (735 of
them, finite and without a cycle), every entry ends one of three ways: the head turns back after reading at most 11
cells, it falls into step after at most 17 cells (from then on the 17 rules carry it to the right end), or it halts at
once, which needs state F on a 0. So the stream really is a shield for the right end: an entry costs it at most 11
cells. But it is not enough for a proof. A trip in step still shifts the whole stream and leaves the cells before the
place where it fell into step to the window, and nothing about the left side stops the window from coming back again
and again. A closed set with "anything on the left" therefore has exits: it shows only that a halt needs the stream to
be used up first, which the window, falling behind, has never come close to.

**What a proof needs.** A closed set: anything on the left, then a stretch that the two trips read by their rules (the
22 rules of `lean/StreamRules.lean`), then the fixed right end, with exits only when the stretch is short. The rules are
proved; the missing part is the bookkeeping of the stretch's left end, where the window works, as a regular set.
*(27 December 2026: a set that describes the stretch only by short words cannot work; see the next section.)*

## The window can eat a whole stream (27 December 2026)

**A tape that halts.** Take the tape of the run at the turning point of step 1,014,413,205. Keep everything left of the
head and the 59 cells of the window from the head on, and put another stream of 241 cells in place of the real one.
Every 24 neighbouring cells of the new stream also occur in the real streams at steps 10^9, 2·10^9 and 3·10^9. The machine
then halts after 411,815 steps. Its first trips cross the whole stream and come back, as in the run; after 120 trips the
turning point has moved from 300 to 15 cells from the right end, and the next trip arrives there out of step. Lean
proves the halt for any tape beyond the 419 cells left of the head that the run visits (`halts_eaten`,
`lean/EatenStream.lean`, compiled evaluation).

**What this rules out.** The plan was a closed set: anything on the left, a stream described by which cells may be
neighbours, and exits only when the stream is short. No such set can work if it describes the stream only by
its words of up to 24 cells and lets the stream get as short as 241 cells: it contains this halting tape. Nothing
found so far suggests that 241 is a limit. A proof has to use more about what the window really writes, or
the length of the stream itself (more than 18,000 cells since step 10^9), for example with a quantity that grows with it.

**How often it happens.** Cut out all but the last M cells of the real stream at 3,000 turning points after step 10^9,
and run 400,000 steps (`c/shortstream.cpp`):

| cells kept, M | 10 | 20 | 30 | 40 | 60 | 80 | 100 | 120 |
|---|---|---|---|---|---|---|---|---|
| tapes that halt | 1,714 | 899 | 347 | 296 | 36 | 13 | 0 | 0 |

So the chance falls by about a factor 10 for every 30 cells. Continued to the 18,000 cells of the real stream this gives
about 10^−600, close to the estimate from the random walk above. It is a heuristic, but it says the same thing twice:
the machine very probably never halts, and only the length of the stream protects it.

The tape was found by a search that draws the stream in steps and keeps the draws that the window eats furthest
(`c/eaten.cpp`).

## Lean

`lean/Blank.lean` (generated): the halting configurations and no halt in 10^7 steps. `lean/Rules.lean` (kernel,
written by `py/rules.py`): the halting situations `halt_E` (`E> 0 0`), `halt_C` (`C> 1 0 0`), `halt_B0` and
`halt_B1` (`B> 0 1 0 0`, `B> 1 1 0 0`): F is entered only from E reading a 0, E only from C reading a 1, C only from
B or F, all moving right. The sweep does not run over a repeated word, so the shift rules used for the other
holdouts do not apply directly.

## Status

Never halts (outside proof, first section). Our own part: no halt in 2·10^10 steps (`c/activezone.c`, direct simulation). The machine halts only when a rightward run meets two 0s
(`E> 0 0`), and only on new cells at the right end. The stream is decoded (above): its rules are proved, and it brings every trip
to the right end in the same way. Everything rests on the active window, whose rules are unknown.

## For later

- (27 December 2026) The window can eat a stream of 241 cells that looks like the real one in every 24 neighbouring cells,
  and the machine then halts (`lean/EatenStream.lean`). So look for a quantity that grows with the stream, not for a set of short
  words.
- (26 December 2026) The trip back is decoded too (five rules) and the window is only the short stretch after the turn where
  the trip right is out of step; a halt needs it to eat the whole stream. See "The trip back and the window".
- (25 December 2026) With the stream decoded, a proof needs a closed description of what the window writes: words of the
  stream grammar above, handed over in step. The stream's 17 rules can be used for everything right of the window.
- The window as a system of its own: its input is the archive cell it moves onto and what the stream sends back,
  its output the cells it leaves to the archive and to the stream. If what the stream sends back depends only on a
  bounded number of cells next to the window (the observation above), the stream can be cut short as in
  1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA, and the model would run much further.
- The transducer of one sweep across the stream, as rules on short words (the stream is made of words like `10`,
  `1110` and `00110`), proved in Lean with symtm. That would prove the translation.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC/lean/check.sh
gcc -O2 -o /tmp/turns holdouts/1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---/c/turns.c
/tmp/turns 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC 1000000000 100000 0     # visits to the two ends
cd holdouts/1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC && gcc -O2 -o /tmp/arrivals c/arrivals.c
/tmp/arrivals 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC 120000000 1000 -1000 100000000 | python3 py/check_translation.py
gcc -O3 -o /tmp/activezone c/activezone.c && /tmp/activezone 20000000000 20      # step, width, turning point, z, window
gcc -O3 -o /tmp/returns c/returns.c && /tmp/returns 400000000 100000000 4500 20 | python3 py/returns.py
python3 py/rules.py                                                               # rewrites lean/Rules.lean
python3 py/stream_rules.py > lean/StreamRules.lean                                # the 17 crossing rules
gcc -O2 -o /tmp/stream_dump c/stream_dump.c && /tmp/stream_dump 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC 1e9 12000 | python3 py/stream.py
/tmp/stream_dump 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC 1e9 12000 | python3 py/sync.py 2000
gcc -O2 -o /tmp/end_dump c/end_dump.c && /tmp/end_dump 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC 1e9 | python3 py/stream_back.py
/tmp/end_dump 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC 1e9 | python3 py/stream_lock.py
mkdir -p /tmp/eat && for i in 1 2 3; do set -- 11000 15000 18000; shift $((i - 1)); /tmp/stream_dump 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC ${i}e9 $1 300 > /tmp/eat/r$i.txt; done
python3 py/eaten.py /tmp/eat                                                      # the halting tape of lean/EatenStream.lean
gcc -O2 -o /tmp/turns2 c/turns.c && /tmp/turns2 1e9 3000 > /tmp/eat/turns.txt        # for c/shortstream.cpp and c/eaten.cpp (200 there)
gcc -O2 -o /tmp/right_end c/right_end.c && /tmp/right_end 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC 3e9 1e6 100
```

## Pages

- [`pages/holdouts/1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC/explainer.html`](../../pages/holdouts/1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC/explainer.html)
- [`pages/holdouts/1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC/proof-status.html`](../../pages/holdouts/1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC/proof-status.html)

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the right. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).
