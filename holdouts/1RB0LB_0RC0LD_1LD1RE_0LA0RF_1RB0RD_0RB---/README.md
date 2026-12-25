# 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---

bbchallenge id 28035. One of the six-state holdouts whose halting from blank tape is open (group G11).

Family **G11-Y** (two counters ticking together, `1RB0LB_0RC0LD` and relatives): this machine is a disguised copy (E0 = 1RB, E1 = 0RD, F0 = 0RB): the same counters with the digits written differently, the same rhythm of left-end extensions, and E1 rare.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LB |
| B | 0RC | 0LD |
| C | 1LD | 1RE |
| D | 0LA | 0RF |
| E | 1RB | 0RD |
| F | 0RB | --- |

## What it does

The tape is, most of the time, `L · engine · R`. Every visit of the head to the engine (an *event*) adds 1 to two binary
counters, one on each side. In the reference machine `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---`, `L` is in 4-cell blocks (`0101` = 1,
`0001` = 0, lowest digit next to the engine) and `R` has one cell per digit, three cells apart (cells 9, 12, 15, … right
of the head), lowest digit nearest the engine. Between some digits of `R` there are fixed stretches (junk) that the carries cross.

- **Left side: clockwork.** When `L` overflows the carry reaches the left end, the tape grows by two cells and `L`
  restarts. The busiest cell (the lowest digit of `L`) turns exactly 2^k times between consecutive left-end extensions, each power twice: 64, 64, 128, 128, …, 2^24
  (first 1.5·10^9 steps, `ymax.c`).
- **The junk.** The change counts per cell (`chg.c`: how often each cell changes between consecutive events over a
  whole period) halve from one digit to the next, with junk stretches between some digits. The junk is written when a
  carry reaches the end of the tape (at irregular event counts); how is not decoded.
- **Where it can halt.** Only in F reading 1; F is entered from D1 (0RF) only. After D1, used about 4·10^7 times in 10^9 steps, the head has read a 0 every time. The rare transition is E1 (306 uses in 10^9 steps), as in the reference machine, where in the reference machine E1 fires when a carry of the right counter reaches a digit for the first time since the last left-end visit: right after the visit at step 2,188,604 it fires at steps 2,188,675, 2,188,767, 2,188,882, 2,189,117, 2,189,592, 2,190,547, 2,192,462, three cells further right each time and after twice the wait each time, as a binary counter reaching new digits. It leads to D here, not F, so this machine halts only if an ordinary carry finds a 1 after D1.

The family: `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---` (reference), `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC---` (the same run, checked cell for cell for
10^10 steps), `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD0LC_0RC---`, `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---`,
`1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` (left-end extensions after 2^k events, each twice, within a few hundred
steps of each other), `1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE---` and `1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE---` (same
right part at the left-end visits, 3·2^k), and the mirror case `1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_1LA---`.

<!-- F02-visit-law:begin -->
## The visit law, and where the run leaves the PR59 machines (F02, 13 November 2026)

**Proved in Lean (kernel), `lean/Visit.lean`.** A *visit*: the head enters a stream `s` (all cells from some cell on)
in state C with a 0 on its left, and comes back in state A two cells further left, the 0 restored and `s` rewritten
to `v(s)`. `Vis s s'` says exactly that, for every tape to the left. The rules, for every stream `s`:

| stream | after the visit | theorem |
|---|---|---|
| `0 s` | `1 s` | `vis_0` |
| `100 s` | `000 v(s)` | `vis_100` |
| `110 s` | `000 v(s)` | `vis_110` |
| `1010 s` | `1010 v(v(s))` | `vis_1010` |
| `1011 s` | `0001 s` | `vis_1011` |
| `1111 s` | the machine halts | `vis_1111_halts` |
| `11101 s` | `10101 s` | `vis_11101` |

`1111 s` halts the machine (`vis_1111_halts`) and `11101 s` becomes `10101 s` (`vis_11101`). Streams starting `11100`
are not closed by a short rule: symbolic execution to 16 cells finds further rewrites and many halting cases
(for example `111000111`), and some prefixes still open. No visit has met `111` in the run below, so none of this
has been used yet.

The run is a sequence of rounds (`start`, `round`, `round_halts`): after 4 steps the tape is `0^inf A> 1 0 S_1` with
`S_1 = 1 0^inf`, and a round turns `0^inf A> 1 0 S` into `0^inf A> 1 0 S'` with `S' = v(1 0 S)`. If a nested visit
halts, so does the visit around it (`vis_100_halts_1`, `vis_110_halts_1`, `vis_1010_halts_1`, `vis_1010_halts_2`).

**The same first four rules as the machines of busycoq PR59.** `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---` and its two
relatives obey `0 s -> 1 s`, `100 s -> 000 v(s)`, `110 s -> 000 v(s)`, `1010 s -> 1010 v(v(s))` too, with the same
rounds; they halt on `1011` (on `111` the three differ). PR59 proves in Rocq that they halt: rounds 1 to 161,210 use
only those four rules and round 161,211 meets `1011`. This machine differs only in what it does on `1011` and `111`.

**Computed (not proved): this machine does not halt there.** `c/vis.c` in
`../1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/` runs the visit law with counts (2^j visits cross the word
in round 2j; counts are kept as 2^e - c). It learns every rule from the machine's own table, by direct simulation of a
visit, and falls back to direct simulation for anything without a rule. Checks: against a direct run of the machine
(every top-level visit of the first 3·10^7 steps, `py/vis_check.py`), against the same algorithm with exact integers
(`py/vis.py`, 1,500 rounds, same tape), and on the PR59 reference machine it halts in round 161,211 on `1011`, as PR59
proves. Result: rounds 1 to 161,210 use the four shared rules only; round 161,211 meets `1011` at the right end of
the word, rewrites it to `0001` and the run goes on. Observed: no halt and no visit to `111` up to round 200,000
(the run is still going; each further 100,000 rounds costs more than the last, the cost grows with the square).

A guess at how `1011` arises (not checked against the run): a count that dies exactly on a block leaves a stale
`110`; a later round whose blocks are aligned two cells earlier reads `0011`, writes `1011`, and comes again. Aligned
one cell earlier it would read `011` and then `111`. Nothing we know excludes a halt of this kind, and nothing proves one.

Tools (all in `../1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/`): `py/visit.py MACHINE NAMESPACE OUT` writes
`lean/Visit.lean` by symbolic execution; `c/vis.c` (`gcc -O2 -o vis c/vis.c; ulimit -s unlimited; ./vis MACHINE [TOPVISITS [DUMP]]`,
two top-level visits per round for machines whose A1 is 0LB, one for A1 = 1LD); `py/vis.py`, `py/vis_check.py`.
<!-- F02-visit-law:end -->

<!-- T7-word-end:begin -->
## The word end: where the only junk comes from, and when it would be dangerous (22 November 2026)

**Proved in Lean (kernel), `lean/Word.lean`.** `visc f n w` makes `n` visits to the stream `w 0^∞` with exact counts,
one block at a time, by the rules of `lean/Visit.lean` (a digit block `000`/`100` passes every second visit on, a
doubler `1010` passes each visit on twice); `run f k` is the word after `k` rounds. `visc_sound` and `run_sound`: what
they compute is what the machine does (after `k` rounds the machine is at `0^∞ A> 1 0 w 0^∞`, after at least `k` steps,
and a `halt` result is a halt of the machine). `halts_of_run`: if some `run` reports `halt`, the machine halts from
blank tape. `not_halts_of_run`: if every number of rounds computes to a word, it never halts. So the question is
exactly whether the word computation ever meets `1111` (and `11100`, which has no proved rule). `lean/WordRun.lean` (`native_decide`, about 5 s) evaluates
the first 2,000 rounds: no halt. (Round `k` sends 2^⌊k/2⌋ visits into the word, so 2,000 rounds are about 10^300
visits; that count is read off the rules, not part of the Lean statement.)

**The only junk is `11` (argument from the rules, checked on the run).** Every block a round writes is `000`, `100`
or `1010`, and each ends in `0`, so the part of the word a round has passed never has two `1`s side by side. A count
(the visits still travelling right) never runs out on a digit block or a doubler: a digit block passes at least one
visit on. It runs out only on a `0` with exactly one visit left, which writes a `1` in front of the cells it did not
reach. Every halting pattern, and `1011`, needs two touching `1`s, and the first pair can only come from such an end:
the count runs out on the last `0` of a digit block right before a block that starts with `1`. We call this a *junk
event*. The count is huge (2^e − c with e large, as in busycoq PR59) everywhere except in the last few dozen cells of
the word, so junk events can only happen at the word end; this is the "carry reaching the end of the tape" of the
earlier sections, and the stretches of `0101…` and `00100…` seen there are ordinary digit blocks and doublers read
with a different grid, not junk.

**When a junk event would be dangerous.** After a junk event the word ends `… 0 1 1 0^∞`, and the block just before
the `0 1 1` was written in the same round. Every block of a round starts 1 or 2 cells into a block of the round before
(busycoq PR59), so the next round meets either `0 0 1 1`: two visits give `0 0 0 1` through `1011` (`junk_offset1`),
harmless; or `0 1 1`: the second visit meets `11100` at the word end, which has no proved rule (`junk_offset2_first`; `visc` reports `stuck`). Which one is decided by the blocks the junk round wrote (PR59's phase rule): after a
`100` block the next round always enters at offset 2; after a `000` block it enters at offset 1 when the block before
is a doubler (which a round enters at offset 2, as PR59's run checks). The block before the junk passed exactly one visit on, so its count was 2 (it writes `000`) or 3 (it
writes `100`). A doubler always passes on an even count, so when the junk round writes doubler, digit, junk, the digit
is `000` and the next round is safe. Danger needs a count of exactly 3 in the digit block before the junk, which needs
a digit block (not a doubler) before that one too.

**The run (computed, not proved).** `c/wordrun.c` (in `../1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/`; `./wordrun 0RD ROUNDS`) runs the same pass with
counts kept as 2^e − c: 300,000 rounds take about 8 minutes, 10^6 rounds about 1.5 hours. Checks: it halts the PR59
machines in round 161,211 on `1011`, as PR59 proves; its word after round 169,999 is, cell for cell, the tape of the
machine-level runner `c/vis.c` run on 1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA--- to the same point (1,055,794 cells);
and its first 2,000 rounds agree with `lean/WordRun.lean` and `py/vis.py`. Result: no halt and no `111` up to round
500,000. There are two junk events, in rounds 161,210 and 194,646, both on the cell just before the word's last `1`, both of the
safe kind: the junk round wrote doubler, `000` (count 2), junk, and the next round met `0 0 1 1` with 4 and 3 visits.
The two machines have the same run until a visit meets `111`, which has not happened.

**Next.** The counts that reach the last few blocks are small and exact, and the end of the word is a short list of
blocks fed by one small count per round. Decide whether a round can ever end digit, digit (count 3), junk: an
invariant of the word end that excludes it would prove that the machine never halts; a round that does it, followed
by a round that reaches the junk with two visits, is a halt.
<!-- T7-word-end:end -->

<!-- T8-end-invariant:begin -->
## No invariant of the word end alone, and how close the run comes (22 November 2026)

The section above ends on a question: is there an invariant of the last few blocks of the word that excludes "a digit
block that took exactly 3 visits, then junk `11`"? There is none: the danger is kept away by the exact size of the count that reaches the end,
which is carried in from the front of the word, not by the shape of the end. Both results below are computed, not
proved; they say where a proof cannot come from.

**The end on its own reaches the danger in 2 or 3 rounds** (`py/endbfs.py K ROUND0 D`). Take the last K = 48 cells
of the real word after round ROUND0, with the block starts of the round that wrote them. Let every later round enter
the window 1 or 2 cells into a block of the round before (the PR59 phase rule) with any count of the form 2^a − d.
(At 48 cells before the end the run brings counts 2^a − d with a from 6 to 18 in nearly every round, and d is 0, 1,
2 or 4 in 96% of them.) Breadth-first search over those inputs, with counts that are exact powers of two (d = 0)
only, reaches `11100` (no proved rule) after 3 rounds from the end of round 11 and of round 2,000 and after 2 rounds
from the end of round 5,000. The same model with the real counts gives the real next window in 98.5% of 200,000
rounds (the rest differ only in the first cells, where a block that starts left of the window overlaps it). So any
proof that the junk stays harmless has to say something about the counts, not only about the blocks at the end.

**One visit more and the run meets `111` two rounds later** (`c/nearmiss.c`, checked on whole words by
`py/nearmiss_check.py`). In each round r of the real run, change the count n at the first block start at least 60
cells before the word end, finish that round and run 6 more on a copy of the word end, the later rounds fed by the
real run's own exact count at a block start left of every changed cell. Over the first 500,000 rounds:

| change at 60 cells before the end | rounds after which a `111` follows within 6 rounds |
|---|---|
| n − 2, n − 1 | 0 |
| n + 1 | 47 |
| n + 2 | 105 |
| 2n | 15,526 |
| n / 2 | 10,524 |

With the same count the copy never leaves the real run (checked: 0 of 20,000 rounds), and every `111` met is
`11100`, the case with no proved rule. For 1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---, where every `111` halts, the
changes give the same counts in the first 200,000 rounds (`nearmiss 0LF`) except n / 2, 9,793 rounds against 4,223,
because there `11101` counts too.
The 152 misses by one or two visits fall in 142 rounds and all have the same shape: the real count is 2^a − 3,
2^a − 2 or 2^a − 1 (for example 8,190 at 59 cells before the end in round 798), one or two visits more make it
2^a − 1, 2^a or 2^a + 1, and exactly two rounds later the pass meets `111` (in the cases replayed on the whole word,
rounds 798, 834, 3,861 and 5,628: `111000` three cells before the end). `py/nearmiss_check.py 798 1` replays that one on the whole word with exact
integers: round 800 meets `111000` at cell 4,867. Taking one or two visits away never led to `111`.

The run therefore comes within one or two visits of `111` about once every 3,500 rounds, and what keeps it
out is the low end of the count, 2^e − c with c the small deficit that busycoq PR59 tracks: it is set at the front
of the word, halves on every digit block and doubles on every doubler on its way to the end. A proof either way
needs a handle on that deficit along the whole word (for PR59 this is what the 161,211-round simulation supplies),
not an invariant of the last few blocks.
<!-- T8-end-invariant:end -->

<!-- T23-deficit:begin -->
## The carry as arithmetic: the count is 2^e − c with a small deficit c (24 November 2026)

**Proved in Lean (kernel), `lean/Deficit.lean`.** Write the count of visits that the pass of `lean/Word.lean` carries
as `n = 2^e − c`. The *level* `e` starts at 0 in every round (the round's single visit), goes up by one at every
doubler and down by one at every digit block (not below 0). The *deficit* `c` obeys four rules:

| the pass meets | it writes | deficit after |
|---|---|---|
| a `0` at a block start | `1` (and reads that cell again) | `c + 1` |
| a digit block `1?0` | `100` if `c` is even, `000` if `c` is odd (`000` at level 0) | `⌊c/2⌋` |
| a doubler `1010` | `1010` | `2c` |
| `1011` | `0001` (and reads that cell again) | `c + 1` |

and the pass stops where `c = 2^e` (no visit left). `visd` is this computation and `visd_eq` proves that it is `visc`
with the count `2^e − c`, for every word, level and deficit `c ≤ 2^e`; `roundW_visd`: a round is `visd` from level 0,
deficit 0. So, with no big numbers anywhere:

- **A round writes parity bits.** Each digit block a round crosses becomes `100` or `000` by the parity of the
  deficit there. A count that is an exact power of two (`c = 0`) leaves every digit block as it is
  (`visd_digit_exact`); only the zeros at block starts (and `1011`) change the deficit, by one each.
- **The count can never exceed 2^level.** The deficit is a natural number, so `n ≤ 2^e` at every block of every
  round. The level is a path that goes up at doublers and down at digits, and the pass ends where the deficit
  catches up with `2^e`, which needs a small level: the word end is where this path comes down.
- **The deficit is small along the whole word (computed).** Over all 3.5·10^10 block starts of the first 200,000
  rounds (`c/deficit.c`): `c = 0` at 28%, `c ≤ 5` at 96%, `c ≤ 9` at 99.8%; the largest is 1,025 = 2^10 + 1 (round
  109,218, 26,110 cells before the end). The tail sits on 2^k and 2^k + 1: a deficit of 1 doubled by a run of
  doublers.

**The danger as arithmetic.** A junk event is the pass stopping on a `0` at a block start, `c + 1 = 2^e` there,
with a `1` right after it. In the first two junk events (rounds 161,210 and 194,646) the round's last blocks were, as
(cells before the end, block, level, deficit): `9 L 2 3`, then the `000` at 5 entered with count 2 (level 3, deficit 6),
its `0` taking one (deficit 7), the digit writing `000` (7 is odd) and handing on count 1, which stops on the `0`
2 cells before the end. The section on the word end shows that a junk event can be dangerous only when that last
digit block takes 3 visits instead of 2. In deficit terms: **a junk event can be dangerous only when the count entering
its last `000` block is odd**, i.e. the deficit there is odd. A doubler doubles the deficit, so a doubler right
before that block always makes it safe; danger needs the parity of the deficit arriving through the digit blocks
before it, which is the parity of a bit of the deficit further left (a run of `k` digit blocks `1?0` with no zero between them turns
`2^e − c` into `2^(e−k) − ⌊c/2^k⌋`).

**The near misses, re-checked.** The changed runs of the section before (one or two visits more, 60 cells before the
end; `c/nearmiss.c` with the level kept, first 200,000 rounds) lead to `11100` 141 times. In 91 of them the changed
count is above `2^level` there (the real deficit was 1 or 2 and the change took it below 0), which no round can
produce: those misses are excluded by the deficit form. The other 50 need deficit 0 (19) or 1 (31) where the run had
1, 2 or 3; nothing found so far excludes them.

**Where this leaves the question.** Halting needs one round whose last digit block before a junk `0` receives an odd
count, followed by a round that reaches the junk with two visits. The deficit form turns every step of that into
small-number arithmetic on the level path and the deficit bits along the word, with no 2^e − c bookkeeping, but it is
still a property of the whole word, not of its end.

**The run, further.** `c/piperun.c` runs the same deficit pass with several rounds in flight (each round stays 8 or
more cells behind the one before; its words are those of `c/wordrun.c`, checked cell for cell after 20,000 rounds,
and `c/deficit.c` after 200,000 rounds). Result, 2,000,000 rounds (about 2 hours with 3 threads; the word is then 12,427,700 cells long): no halt and no `111`. There are 12 junk events, in rounds 161,210, 194,646, 757,565, 906,775, 1,042,306, 1,489,725, 1,731,288, 1,768,130, 1,794,988, 1,799,191, 1,802,854 and 1,975,596, and all 12 have the same shape: the round's last blocks are a doubler, then `000` (count 2, even deficit), then the junk `0` before the word's last `1` (the cells read `1010 000 1 1`); each time the next round enters at offset 1 and passes through `1011` (12 uses of `1011`, one after each junk event). No junk event has yet had a digit block before its last `000`, the only way to an odd deficit there. Continued from the saved word to round 3,000,000 (`./piperun 3 3000000 50000 OUT p2M.txt 2000000`, about 7 hours): no `111`; two more junk events, in rounds 2,717,689 and 2,959,136, both of the same safe shape. 14 junk events in 3,000,000 rounds, all after a doubler. Then to round 4,000,000 (resumed from saved words at 3,000,000, 3,400,000 and 3,800,000, 4 threads): no `111`; four more junk events (rounds 3,123,460, 3,199,248, 3,856,195 and 3,951,813), all of the same safe shape. 18 junk events in 4,000,000 rounds, all after a doubler; the word is then 24,856,760 cells long. Then to round 5,000,000 (checkpoints every 250,000 rounds): no `111`; three more junk events (rounds 4,086,395, 4,196,223 and 4,574,047), all of the same safe shape: 21 junk events in 5,000,000 rounds, all after a doubler. The word ends that occur are not a small closed set (the last 24 cells take 285 different values in rounds 1,001 to 100,000, and new ones keep appearing), so a proof that only looks at the end of the word is not available. Then to round 6,000,000: no `111`; eight more junk events (rounds 5,305,818, 5,396,821, 5,425,937, 5,531,815, 5,647,691, 5,958,656, 5,979,226 and 5,991,215), all of the same safe shape: 29 junk events in 6,000,000 rounds, all after a doubler; the word is then 37,285,969 cells long. Then to round 7,000,000: no `111`; five more junk events (rounds 6,369,130, 6,417,112, 6,684,607, 6,759,504 and 6,808,907), all of the same safe shape: 34 junk events in 7,000,000 rounds, all after a doubler; the word is then 43,501,477 cells long. Then to round 8,000,000 (run in short segments by `c/piperun_driver.py`, which checkpoints the word after each segment so the run survives machine restarts): no `111`; five more junk events (rounds 7,034,049, 7,094,448, 7,288,470, 7,462,221 and 7,588,796), all of the same safe shape: 39 junk events in 8,000,000 rounds, all after a doubler; the word is then 49,715,076 cells long. Then to round 9,000,000 (same driver): no `111`; two more junk events (rounds 8,184,333 and 8,817,604), both of the same safe shape: 41 junk events in 9,000,000 rounds, all after a doubler; the word is then 55,929,347 cells long. Then to round 10,000,000 (same driver): no `111`; eight more junk events (rounds 9,009,693, 9,272,205, 9,284,616, 9,441,055, 9,497,832, 9,499,561, 9,691,191 and 9,989,346), all of the same safe shape: 49 junk events in 10,000,000 rounds, all after a doubler; the word is then 62,144,895 cells long. (The round after 9,499,561 met `1011` with deficit 2 instead of 1, because the junk of round 9,497,832 had changed the cells in front of it; it was still harmless.) Then to round 11,000,000 (same driver, as a restartable long-run job): no `111`; six more junk events (rounds 10,054,549, 10,261,290, 10,334,625, 10,762,807, 10,954,860 and 10,982,171), all of the same safe shape: 55 junk events in 11,000,000 rounds, all after a doubler; the word is then 68,359,405 cells long. (The round after 10,054,549 again met `1011` with deficit 2; it was harmless.) Then to round 12,000,000 (same job): no `111`; eleven more junk events (rounds 11,001,825, 11,018,217, 11,126,736, 11,334,119, 11,370,481, 11,411,636, 11,551,715, 11,675,563, 11,844,141, 11,939,470 and 11,968,437), all of the same safe shape: 66 junk events in 12,000,000 rounds, all after a doubler; the word is then 74,573,282 cells long. Then to round 15,000,000 (same job): no `111`; sixteen more junk events (rounds 12,110,042, 12,531,130, 12,588,780, 12,803,575, 13,258,960, 13,274,468, 13,551,022, 13,667,285, 13,857,709, 13,901,434, 14,005,769, 14,350,524, 14,469,504, 14,607,296, 14,971,199 and 14,972,152), all of the same safe shape: 82 junk events in 15,000,000 rounds, all after a doubler; the word is then 93,217,927 cells long. Then to round 20,000,000 (same driver, resumed from the word at round 15,000,000, 2 threads): no `111`; 31 more junk events (rounds 15,008,755, 15,249,086, 15,487,586, 15,574,923, 15,598,023, 15,837,350, 16,106,340, 16,113,457, 16,166,752, 16,217,453, 16,669,467, 16,865,597, 16,978,005, 17,130,804, 17,139,973, 17,178,316, 17,327,170, 17,336,893, 17,390,762, 17,486,588, 17,547,449, 17,850,010, 17,885,700, 17,949,351, 18,038,150, 18,107,150, 18,122,254, 18,763,444, 19,273,328, 19,789,854 and 19,992,235), all of the same safe shape, each followed by a round through `1011`: 113 junk events in 20,000,000 rounds, all after a doubler; the word is then 124,290,472 cells long. Behind a round's last doubler (the shapes of `lean/JunkShapes.lean`), two blocks with a count of 4 to 7 would be junk with j = 2; the run's junk-window log shows two blocks with count 8, one visit above that window, 7 times in these 5,000,000 rounds (rounds 15,032,572, 15,474,635, 15,942,551, 16,681,634, 18,049,496, 19,369,536, 19,670,558), and never a count in it.
<!-- T23-deficit:end -->

<!-- T23b-junk-geometry:begin -->
## Junk after a digit needs one count in a narrow window, and the run misses it by one visit (27 November 2026)

This section tries to prove that a junk event always comes right after a doubler (the safe shape), and shows where that
attempt stops. Write `n` for the *remaining count* (the visits still to deliver, `2^e − c` in the section above). It
becomes `n − 1` at a `0` at a block start, `⌈n/2⌉` at a digit block and `2n` at a doubler, and the round stops on the
`0` where it reaches 0.

**Where the geometry forces it.** A junk event stops on the `0` just before the word's last `1`, and that `0` is the
last cell of the last digit block B3 of the round before. The phase rule (each block of a round starts 1 or 2 cells
into a block of the round before, from busycoq PR59, observed in this run, not proved here) then forces the shape.
Every block the earlier round wrote ends in `0`. So the junk round's last block, before the stop, starts on the last
cell of the earlier block B2, which must be a digit (3 cells into a doubler is not allowed). If the junk round's block
before that is also a digit (the case that can be dangerous), it starts on the last cell of B1, which must be a digit
too. Call this geometry **G**: the earlier round's last three blocks are digits, and the next round's blocks start on
the last cells of the first two. In G each of the two blocks takes one visit on its `0` and halves, so the round stops
on the junk cell exactly when it enters B1's last cell with `nX` = 4 to 7 visits (`junk_after_digit_count`). The
dangerous count 3 in the last block is `nX` = 6 or 7.

**Proved in Lean (kernel, `lean/Deficit.lean`): two rounds over the same digits pull together.** Let the earlier round
enter a digit block with `m` visits (`z = 1` if the block starts with `0`), and the later round enter on the block's
last cell with `n`. One block later the gap `δ = n − 2m` has become `⌊δ/2⌋ + z − (m − z) mod 2` (`offset2_gap`).
So a gap in [−3, 2] stays there and a larger one shrinks (`offset2_gap_bound`). Then `nX = 2·m1 + δ`, where `m1` is
the earlier round's count at B1. The earlier round passes on exactly one visit after B3, so its counts at B1, B2, B3
cannot be very small.

**Computed (`c/junkgeom.c`, first 400,000 rounds): the margin is one visit.** G occurs in 133,387 of the 400,000
rounds, a third of them. In every one, `nX` is at least 8, never in the window 4 to 7, so no junk after a digit. That
matches the 113 junk events up to round 20,000,000, all after a doubler. But the margin is thin:

- `m1` is 15 in 76% of the G rounds, and its smallest values are 5 (12 times), 6 (976) and 7 (19,215).
- The gap `δ` takes every value from −6 to 6, plus 8.
- `nX` = 8, one visit above the window, occurs twice (rounds 341,090 and 375,512, with counts 6, 3, 2 in the earlier
  round). `nX` = 10 occurs 96 times.

So no bound on the end alone can prove the safe shape. The smallest `m1` seen (5) with the smallest gap seen (−6)
would give `nX` = 4, inside the window. The run stays out only because those extremes never coincide. A proof would
need a bound on the gap `δ` carried along the whole word (doublers double it, digits halve it, as above) together with a
lower bound on the earlier round's last counts. The two runs at `nX` = 8 show that any such bound has to be exact to
within one visit. This is the same picture as the near misses above (one or two visits more and the run meets `111`).
The question looks like a property of exact arithmetic along the whole word, not of the word end, and is left open.

**The margin does not thin out (computed, rounds 11,000,001 to 11,030,000).** The same measurement, started from the saved word at round 11,000,000 (68,359,405 cells; `junkgeom.c` with the word loaded from a file), gives nearly the same picture as the first 400,000 rounds. G occurs in 10,146 of the 30,000 rounds (34%, against 33%). `m1` is 15 in 77% of them (76%), and `m1` takes the same values 5 to 8 and 11 to 15, never 9 or 10. The gap `δ` again lies in −6 to 6, plus 8. The smallest `nX` is 10 (7 times), so again no junk after a digit. `nX` = 8 does not occur, which fits its rate in the first 400,000 rounds (2 in 133,387 G rounds, so about 0.15 expected here). The extremes that would reach the window still never coincide: `m1` = 5 comes only with `δ` = 3, `m1` = 6 only with `δ` ≥ −2, and `m1` = 7 only with `δ` ≥ −4. So the near misses look statistically stationary over a 27-fold growth of the word, but the run gives no closed set of end shapes that a proof could use.
<!-- T23b-junk-geometry:end -->


<!-- L16-junk-shapes:begin -->
## Every junk shape, for every length (7 December 2026)

This settles the shape side of the junk question: every way the junk `11` can be left is listed, and each shape is
either proved harmless for every count or harmless exactly when one count misses a window of known size.

**The shapes (from the token picture of the sections above).** A round leaves tokens `000` (A), `100` (B) and
`1010` (D). The next round cuts one block per token, starting one or two cells before the token's end (the phase
rule): a B or D token is read as a doubler when the last token other than A before it is a D, and as `0 1 0`
otherwise; an A token is read as `0 0 0` or `1 0 0`. A stop leaves two `1`s side by side only on a block `0 1 …`,
and that needs `0` as the leftover, that is, a B before it with only A's in between. Going back from such a stop to
the round's last doubler: the doubler must have read a B (after a D the leftover is never `0` again before the next
doubler), and every block between is `0 a 0` (`a` = 1 for a B token, 0 for an A token). So **every junk event is
`D`, then the round's last doubler on the first B after it, then `j` blocks `0 a 0`, then the stop**, and `j` is all
that varies. This was checked on the run: the stop it predicts from the tail of the round before and the count is the
real one in all 19,404 rounds compared (rounds 3 to 20,000) and in all 399,998 rounds of the margin run below.

**Proved in Lean (kernel only, `lean/JunkShapes.lean`).** `zchain`: a pass that enters `j` blocks `0 a 0` with count
`c`, `2^j ≤ c < 2^(j+1)`, crosses them and stops on the next `0`, leaving block `i` as `bit(c / 2^i) 0 0`; with a `1`
after that `0` this is a junk event. `zout_zero_iff`: the blocks are all left `000` exactly when `c = 2^j`. All
`000` is the safe shape (the next round meets `0 0 1 1` and passes through `1011`, `junk_offset1`); any `100` among
them is the dangerous one (the next round can meet `0 1 1`, `junk_offset2_first`). A doubler sends an even count, so:

| j | junk when the doubler sends c in | dangerous for | status |
|---|---|---|---|
| 0 | never: an even `c ≥ 2` passes the `0` (`no_block_no_stop`) | | proved |
| 1 | `{2}` | nothing: the only even count in `[2, 4)` is 2 (`one_block_safe`) | proved |
| 2 | `{4, 6}` | `c = 6` | needs a count |
| 3 | `{8, 10, 12, 14}` | `c = 10, 12, 14` | needs a count |
| j | even `c` in `[2^j, 2^(j+1))` | every one but `2^j` | needs a count |

`py/junkshapes.py MAXLEN` checks the table by brute force on the word pass for every tail of up to MAXLEN tokens.

**Why the 113 junk events were harmless.** All 113 (rounds 161,210 to 19,992,235) are `j = 1`: doubler, `000`, junk.
That shape is harmless for every count, so their safety is now a theorem, not luck. A halt needs a junk event with
`j ≥ 2`, which has never happened.

**How close the run comes, by j (computed, `c/junkpair.c` + `py/junkmargin.py`, rounds 3 to 400,000).** For each
round, j is read off the tail of the round before and c is the count the round's doubler actually sent.

| j | rounds | junk window for c | smallest c seen | margin above the window |
|---|---|---|---|---|
| 0 | 70,955 | none | 2 | |
| 1 | 35,876 | 2 to 3 | 2 (rounds 161,210 and 194,646: the two junk events, safe) | |
| 2 | 25,753 | 4 to 7 | 8 (rounds 341,090 and 375,512), then 10 | 1 visit |
| 3 | 19,038 | 8 to 15 | 22 | 7 |
| 4 | 13,924 | 16 to 31 | 52 | 21 |
| 5 | 13,638 | 32 to 63 | 120 | 57 |
| 6 | 10,694 | 64 to 127 | 248 | 121 |
| 7 | 9,186 | 128 to 255 | 504 | 249 |

(Another 158,188 rounds had no B behind the last D of the round before, which leaves `0 0` before its stop cell, so
no junk at all; the junk window agreed with the real stop in every round, `MISMATCH` 0.) From `j = 3` on the run
brings about four times the bottom of the window (`c ≈ 2^(j+2)`), as one expects: the round before crossed the B
and the j blocks with its own count `m ≈ 2^(j+1)`, and the next round brings about twice that (the gap of
`offset2_gap`: `c − 2m` lies between −6 and 10 in the first 30,000 rounds). The only tight case is `j = 2`, where `c = 8` twice (the same two rounds as `nX = 8` above) against a
window ending at 7: the "one visit" margin of the section before is this row. So the open question is now one
inequality with a known shape: **whenever the round before ends `… D A* B x y`, the next round's doubler at that B
sends at least 8 visits** (and the analogous `c ≥ 2^(j+1)` for longer tails, which the run keeps with a wide margin).
It is still a statement about counts that come from the front of the word, so it is not proved here.
<!-- L16-junk-shapes:end -->

<!-- J12-11100-closure:begin -->
## The `11100` case at the word end is a rule, and what the closure leaves (21 December 2026)

The sections above stop every computation at a visit that meets `11100`, the case with no proved rule, and count
the second visit of a dangerous junk event (`0 1 1` at the word end, entered at offset 2) as such a stop. At the
word end that visit is not open: the stream there is `1 1 1 0^∞`, and a visit to it is a fixed 34-step computation
that reads nine cells.

**Proved in Lean (kernel, `lean/Word.lean`).**

- `vis_111e`: a visit turns `111000000 s` into `000000101 s`, for every `s` (34 steps, nothing nested).
- `vis_111e2`: a visit turns `1110000100000 s` into `0001010100101 s` (70 steps), the one other `11100` shape the
  stress test below met.
- `visc` and `visd` (`lean/Deficit.lean`) use both rules; `visc_sound`, `visd_eq` and the 2,000-round check of
  `lean/WordRun.lean` are re-proved with them. `stuck` now means a visit meets `11100` followed, within the next
  four cells, by a pattern other than these two. Neither can happen at the word end.
- `junk_offset2_end`: two visits to `0 1 1 0^∞` give `0 0 0 0 0 0 1 0 1 0^∞`. So a dangerous junk event (any `j ≥ 2`
  of "Every junk shape, for every length") does not halt the machine when the next round reaches it with two or
  more visits. The word that comes out is made of `000` and `1010` blocks again, with no two `1`s side by side.

**The closure over every dangerous junk word (computed, `py/junkclosure.py 5 2048`).** This takes every dangerous
junk word of `py/junkshapes.py` up to five tokens after the doubler (608 words), then a next round with each lead-in
(`0`, `10`, `00`) and each count from 1 to 2,048 (3,735,552 cases). It uses the proved rules, and every other visit
to `111` is simulated on the machine. No case halts. The only `111` visit met is `111000000` (`vis_111e`). In
exactly the 3,707,200 cases where that rule fires, the word comes out clean. The remaining 28,352 are rounds whose
count runs out before the junk, so the junk `11` stays at the end. In 7,104 of them the count runs out on the cell
just before it, which leaves `111` at the word end. In 2,892 the count runs out on another `0` before a `1`, which
leaves a new `11` inside the word.

**Stress test (computed, `c/nearmiss111.c`).** This repeats the near-miss perturbations of "How close the run
comes": in every round, change the count by −2, −1, +1, +2, ×2 or ÷2 at one block start, then follow the changed run.
With depth 200 and 20 more rounds, over 200,000 rounds, that is 1.2 million changed runs. Visits to `111` with no
rule are simulated on the machine instead of being counted as danger. 10,643 such visits occur: 10,638 are
`11100` at the word end (`vis_111e`) and 5 are `11100001 0^∞` (`vis_111e2`). There is no halt and no `1111`. With
depth 60 and 30 more rounds, over 400,000 rounds (2.4 million changed runs), 21,036 such visits occur, all at the
word end, and none halts. Before, the near-miss table above counted every one of these as dangerous.

**What the closure does not settle.** A closure of the word end alone is still not closed once `11100` has its
rule. `py/endbfs_direct.py 48 2000` uses the model of "No invariant of the word end alone" (any count `2^a`,
a = 6 to 18, at 48 cells before the end), and every other `111` visit is simulated. It reaches `1111` in 4 rounds,
from the ends of round 11 and of round 2,000. Every halt the closure finds goes through one of two routes:

1. a round whose count runs out on the `0` just before a junk `11` that is still there, which leaves `111` at the
   word end; a later round that enters on the cell before it then meets `0 1 1 1` and halts;
2. a count that runs out in the middle of the window on a `0` before a `1`, which leaves `11` inside the word; a
   later `111` there has more of the word after it, and `11100 1…` can halt.

So the junk condition of the one-lemma board becomes narrower. A dangerous junk event is not a halt if the next
round reaches it with at least two visits. A halt now needs a junk `11` that a round fails to reach (route 1), or a
junk `11` away from the word end (route 2). The run has neither: in 20,000,000 rounds every junk event was followed
by a round that passed through it. Both routes are again statements about the counts that reach the end, not
about the shapes there.
**With realistic next-round counts (25 December, `py/junkclosure.py 6 0 -6 10`).** Consecutive rounds bring
counts about twice apart. At the same block the run shows `c − 2m` between −6 and 10 ("Every junk shape"). So the
closure is restricted to next-round counts `2n − 6` to `2n + 10`, where `n` is the junk round's count, over the
3,072 dangerous junk words up to six tokens after the doubler (156,648 cases). There is still no halt, and 146,604
cases come out clean. Route 1 (the count runs out just before the junk, leaving `111` at the end) remains in 4,736
cases, and only for words of four or more tokens: none with three or fewer, which includes the tight `j = 2` row.
Every value of the gap from −6 to 10 gives some. In 5,300 cases (40 of them with three tokens) the next round does
not reach the junk at all. With the gap widened to −20 to 30, route 2 (a new `11` inside the word) also shows up
with three tokens (20 cases). So the gap spread alone does not exclude either route. A proof still needs the counts.

<!-- J12-11100-closure:end -->

## Events, third round

Here E0 = 1RB, E1 = 0RD and F0 = 0RB (reference `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC---`: E0 = 0RD, E1 = 1RB, F0 = 0RC).
The head is in state A on cell 3 only in phase 1, and the tapes there are exactly the reference's events 2, 4, 6, …
(2,097,151 events compared, 3·10^8 steps): one event here is the reference's left increment and the following right
increment done in one pass (the head carries over the left counter, comes back through the engine and carries the
right counter). `lean/Events.lean` (8 theorems): the reference's left rule composed with each of its right rules,
for every size; the left carry takes 14n steps where the reference takes 12n. Coverage: 90.4% of the 524,287 events of
the first 10^8 steps (the uncovered ones are the reference's uncovered right events). Halting needs D1 followed by a
1, as in the reference.

## Status

Open. Lean, kernel only: the halting configurations and 10^4 steps (`lean/Blank.lean`), the sweeps of the run (`lean/Rules.lean`), the left-and-right increments in one pass, 8 theorems (`lean/Events.lean`). The pass over the word in deficit form, the count as 2^e − c, and the gap between two rounds over the same digit blocks (`lean/Deficit.lean`). Every junk shape behind a round's last doubler, for every length j: junk exactly when the doubler sends 2^j to 2^(j+1) − 1 visits, harmless exactly at 2^j, so j = 1 (all 113 junk events so far) is always harmless (`lean/JunkShapes.lean`). `11100` at the word end is a rule (`vis_111e`, `vis_111e2`, `junk_offset2_end`): a dangerous junk event that the next round reaches with two or more visits leaves a clean word. `native_decide`: 10^7 steps and the first 2,000 rounds. C: no halt in
10^11 steps, and no `111` in the first 20,000,000 rounds of the word pass.

## Next steps

The junk shapes are now all listed ("Every junk shape, for every length" above): a halt needs a junk event with j ≥ 2 blocks behind the last doubler, and that needs the doubler to send fewer than 2^(j+1) visits where the run brings at least 2^(j+1) (j = 2: at least 8, twice exactly 8 in 400,000 rounds; j ≥ 3: wide margins). Next: prove that lower bound, which is the gap bound below restricted to the tail `D A* B` + j tokens.

A junk event after a digit needs geometry G and a count of 4 to 7 at its first block (see "Junk after a digit needs one count in a narrow window" above); the run keeps that count at 8 or more, with a margin of one visit. Next: a bound on the gap between consecutive rounds' counts along the whole word (`offset2_gap` is the digit step; the doubler step and the changes of phase are missing), together with a lower bound on the last counts of a round; or keep the run going (`c/piperun_driver.py` under the long-run tool).

## Scripts

- `c/piperun.c` also runs 1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD--- (`PIPE_MODE_A=1`, its `lean/Word.lean`) and logs the junk window of `lean/JunkShapes.lean` each round (`NEAR`, `HIST`, `MISC` lines); `c/piperun_driver2.py TARGET SEG THREADS [a]` runs it under the long-run tool with that log in the checkpoint.
- `py/junkshapes.py MAXLEN`: the junk shapes by brute force on the word pass (checks the table of `lean/JunkShapes.lean`); `c/junkpair.c` (`./junkpair ROUNDS > pair.txt`, 400,000 rounds in about 25 minutes) logs the tail of each round and the next round's count, and `py/junkmargin.py pair.txt` gives the margin per j.
- `py/events.py` writes `lean/Events.lean` (`--coverage STEPS [SHOW]`: match every event of the run against the rules).
`py/rules.py` writes `lean/Rules.lean` (with `../1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py/g11rules.py`). The C
tools of the batch are in `../1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/c/` (`gcc -O2 -o X X.c`): `ymax.c` (turns of
the busiest cell between end extensions), `chg.c` (change counts per cell between events), `usage.c` (transition
counts), `lockstep.c` (two machines side by side), `trlog.c` (every use of one transition), `longrun.c` (a long run).


## First look

Growth class **exp/exp** (left: exp, exponent 0.073; right: exp,
exponent 0.067). After 1,000,000,000 steps: 252 cells visited (88 left of the
start, 153 right), 82 ones.

- left, step 553,688,847: `B>0 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^2 1 0 1 0^4 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^4 1 0^2 1 0 1 0^4 1 `
- left, step 810,906,975: `B>0 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^4 1 0^2 1 0 1 0^4 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0^2 1 0 1 0^7 1 0 1 0^`
- right, step 551,602,216: `1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1^2 0 1 0 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1 0 1 0 1 0^3 1 0^3 1 0 1 0 1^2 0 1^2 0 1 0 1 0 1^2 0 1^2 0 1 0 1 0 1^2 0 1^2 0 `
- right, step 946,794,279: `1 0 1 0^3 1 0 1 0 1 0 1 0 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1 0 1 0 1 0 1 0 1 0^3 1 0^3 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1 0 1 0 1 0^3 1^2 0 1 0 1 0 1^2 0 1^2 0 1 0 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1 0 1 0 1 0^3 1 0 1 0 1^2 0 1^2 0 1^2 0 1 0^3 1^2 0 1^2 0 1 0 1 0 1^2 `

## Pages

- [`pages/holdouts/1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/explainer.html`](../../pages/holdouts/1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/explainer.html)
- [`pages/holdouts/1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/proof-status.html`](../../pages/holdouts/1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC---`](../1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC---/README.md): 8,749,634 configurations, the last at step 9,999,999 here and step 9,999,093 there
- [`1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---`](../1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---/README.md): 8,749,634 configurations, the last at step 9,999,999 here and step 9,999,093 there
- [`1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---`](../1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---/README.md): 8,749,930 configurations, the last at step 9,999,999 here and step 9,999,389 there
- [`1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---`](../1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---/README.md): 6,666,345 configurations, the last at step 9,999,999 here and step 9,165,397 there

<!-- end of related machines -->
