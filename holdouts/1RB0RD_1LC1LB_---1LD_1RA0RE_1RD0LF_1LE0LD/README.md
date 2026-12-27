# 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD

bbchallenge id 180739. One of the six-state holdouts whose halting from blank tape is open (group G13). Family: **array of (10)-counters behind a growing (10) run**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RD |
| B | 1LC | 1LB |
| C | --- | 1LD |
| D | 1RA | 0RE |
| E | 1RD | 0LF |
| F | 1LE | 0LD |

## What it does

Write a for the pair 1 0. Each time the head is at the left end in state E, the tape reads E>1 a^N 1^2 0 1^2 0 a^K 1^2 0 &hellip;: a long run of N pairs, two markers, a second long run of K pairs, and then many shorter runs of pairs, each followed by a marker 1^2 0 or 1 0^2. At step 2,157,249 N = 527 and K = 385; at step 19,526,315 N = 1,052 and K = 964.

So the tape looks like an array of counters, each a run of pairs, and the two kinds of markers look like a bit attached to each counter. The head sweeps the whole array; how one sweep changes the counters is not yet worked out.

### Halting

The machine halts when it reads a 0 in state C (C0 is the halting transition). C is entered from B on a 0 (B0 = 1LC), so a halt needs 0 B>0 reached moving left, which needs two adjacent 0s. Inside the word the only double 0s are in the markers 1 0^2.

## Phase 2 results

`lean/Rules.lean` proves three shift rules for every n (D and A over `(10)^n`, E over `(01)^n`).
`py/leftcounter.py` checks the left-end counter: at F-left samples `F>0 0 a^n X Y W` (a=10, P=110, Q=100), (X,Y)
cycles (P,P) (Q,P) (P,Q) (Q,Q) (P,aP) (Q,aP), with n going up by 7 per cycle; in 10^9 steps 981 transitions follow it
(164 cycles), and 4 at the start do not; the last n is 1151. The rest of the tape W changes too and has no map yet.

## Decode (14 December 2026)

See [decode/NOTES.md](decode/NOTES.md): one trip in four reaches the right end. That trip is itself a bouncer: shrinking back-swings, then a crawl of 8 cells forward and 6 back (observed).

## Status

Open. Lean: no halt in 10^13 steps (`lean/Run13.lean`, `native_decide`), the halting configurations (`lean/Blank.lean`). Lean (`lean/Rules.lean`, kernel): the shift rules `shiftD`, `shiftA` (over `(10)^n`, leaving `(01)^n`) and `shiftE` (over `(01)^n`, leaving `(10)^n`), for every n and any surrounding tapes. Trusted: the left-end six-step counter (`py/leftcounter.py`). The full map is not found.

## Later

1. Sample at E-left and at the right end; write each tape as a list of (pair count, marker) and find the sweep rule.
2. Check whether the two long runs N and K grow linearly in the number of sweeps and what feeds them.
3. Look at what happens when a counter between markers reaches 0 (the only place a double 0 could meet B).

## Family screen (F09, 13 November 2026)

The 22 machines of family F09 were screened in one way, to decide which family each belongs to. `holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/screen/screen.py`
runs the machine from blank tape for 2·10^10 steps and, at the first new leftmost and rightmost cell after each
threshold 10^6·4^k, compresses the tape twice: repeats of a word of at most 40 cells (level 1), then repeats of
groups of such tokens (level 2). A bounded description keeps the number of level-2 tokens bounded while the tape
grows. The long runs use the macro simulator `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c`, sampled at one record per leading digit of the step count.
Everything in this section is observed in one run; none of it is proved.

| record | step | visited cells | cells in no repeat | repeats | level-2 tokens | largest repeat / tape |
|---|---|---|---|---|---|---|
| right | 256,000,097 | 114,381 | 2,011 | 5,728 | 6,654 | 0.02 |
| right | 1,024,003,651 | 419,103 | 6,763 | 21,218 | 24,137 | 0.01 |
| right | 4,096,008,437 | 1,661,759 | 26,591 | 84,911 | 96,613 | 0.00 |
| right | 16,384,032,961 | 6,668,265 | 103,396 | 341,205 | 387,336 | 0.00 |

**Proposed family: F11, defect gases and irregular zones** (a working zone at the right end that moves right and leaves a frozen irregular sea behind).

This machine stopped being a bouncer early in the run. The last new cell on the left (cell −1,973) was reached before step 6.4·10^7, and since then the head has stayed near the right end: in the eight successive doublings of the step count from 6.4·10^7 to 1.6·10^10 its greatest distance from the rightmost visited cell was 19,277, 24,350, 25,882, 29,767, 35,564, 39,489, 41,342 and 37,190 cells (`c/front.c`), while the right end moved from cell 54,852 to cell 6,666,290, in proportion to the steps (about 0.4 cells per 1,000 steps).

What is left behind is frozen and does not compress: 24,137, 96,613 and 387,336 level-2 tokens at 10^9, 4.1·10^9 and 1.6·10^10 steps for 419,103, 1,661,759 and 6,668,265 cells (one token per 17 cells each time). It is runs `(10)^k` and `(01)^k` with k mostly below 40, separated by single cells. The first 4,400 cells (`(10)^1153 111 (01)^1054 …`) are the same at the three records.

So the description is not bounded and the tape is not a list that is swept: it is an irregular sea written once by a zone of some tens of thousands of cells at the right end. F11. The zone itself is where a proof would have to work; its depth grew by a factor of about 2 while the tape grew by a factor of about 120.

Next step: Describe the working zone: the tape within 50,000 cells of the right end at successive records, compressed, to see whether it is a counter of slowly growing length that is carried along.

## Is the left end sealed? (25 December 2026)

The last visit to the left end is near step 4.4·10^7. The question was whether the tape left behind stops the head from coming back.

**No stretch of tape is a wall** (Lean, `lean/NoSeal.lean`, kernel; no `native_decide`). Call a *visit* of a word w an entry from the right in state
D, E or F that ends with the head leaving on the right. For every word w: some finite list of visits turns w into any
other word of the same length (`rewrite_any`), and some finite list of visits followed by one more entry carries the head across w to the
left (`no_wall`). The theorem lets us choose the entry states freely; it does not say which tapes on the right produce them. So a seal cannot be
proved from the frozen tape alone. A proof would have to use what the active zone does.

**What keeps the head away is distance** (observed, `c/tail.c`). Count the trips back from the right end by depth, a trip being
what happens between two new rightmost cells. From step 10^8 to 2.4·10^10 (9,778,046 new cells):

| depth at least | 1,000 | 5,000 | 10,000 | 20,000 | 30,000 | 40,000 | 50,000 |
|---|---|---|---|---|---|---|---|
| trips | 779,386 | 140,764 | 28,213 | 1,753 | 114 | 5 | 1 |

Beyond 5,000 cells the count falls by a factor 10 about every 8,000 cells. The counts for steps 10^8 to 6·10^9 and for 6·10^9 to 1.2·10^10 agree
(7,255 and 7,239 trips beyond 10,000 cells), so the zone looks statistically steady. The right end moves 0.4 cells per 1,000 steps
and was 9.8 million cells away at the end. If the law goes on, the chance of ever seeing the left end again is below 10^-1000.
This is an extrapolation, not a proof.

**The active zone does not repeat** (observed). At the right end, the tape next to the end was compared between visits
at periods 1, 3, 5 and 7 times powers of 2 over 10^9 steps: no period, already for the last 64 cells.

**What a halt needs** (`c/near.c`). The machine halts exactly when A reads a 0, the next cell is 1, and the tape to the left of A ends in
`0 0 1^k`, k ≥ 0. In 3·10^9 steps A read a 0 followed by a 1 55,976,146 times, always with `101` or `1011` on its left (9 different 8-cell contexts).

The next section explains why.

## The exact halting condition (25 December 2026)

**The machine halts from blank tape exactly when A at some step stands on the first cell of `1 1 0 0 0 1`** (Lean, `halts_iff` in
`lean/HaltWord.lean`, kernel). The halt comes 10 steps later, whatever the rest of the tape is.

**Why the turns always show `101` or `1011`** (Lean, `turn_context`). At a turn A reads 0 and the next cell is 1. A is entered only from D writing a 1.
Going back through D, E and A, the last moves can only have written `101`, `1011` or `0011`, and `0011` is written only by A crossing `11000`.
So the first two are the only contexts of a run that goes on, and the third is the halt.

**How close the run comes** (observed, `c/hunt.c`). In four runs of 10^11 steps (the real one, and three with one cell changed at step 10^8)
A met `1100` 23,036 times after the first steps. The next cell was a 1 every time; a halt needs `01` there. So `11000`, let alone `110001`, was never met.

**Is the word impossible?** Probably not for a local reason (observed).

- Changing one random cell among the last 3,000 (`c/pert.c`, 60,000 trials, 10^6 steps each): 1,849 changes wrote `110001` themselves, and 524 of those led to a halt.
  Of the other 58,151 changes only 2 did. So the word is hard to reach, but a tape that does not contain it can still make it.
- n-gram closures (left and right halves known by their words of n cells) reach a halt for n = 4, 6, 8, 10, 12 and 14; n = 16 ran out of room.

**No halt in 10^13 steps** (computation, `c/blockhunt.c`: a table run over 12-cell blocks, compared with a cell-by-cell run up to 4·10^8 steps).
The run from blank tape reached step 10^13 with its right end about 4.06·10^9 cells out; the head never went back more than 75,108 cells after the
last visit to the left end. Three comparison runs of the same length, each with one cell changed at step 10^8, did not halt either. If a halt has a steady
rate in the active zone, 4·10^13 steps without one put it below about 7.5·10^-14 per step (95%). That is a heuristic, not a bound on this run.

A proof of non-halting needs a property of the run's own tape that a single changed cell can break. If there is none, a halt is a matter of time.

## Walls and stray cells (25 December 2026)

Call two equal neighbours a *wall* (`00` or `11`) and the number of cells from one wall to the next the *gap*. In the `1010…` sea walls of
the two types alternate with even gaps; an odd gap, between two walls of the same type, is a *stray cell*.

**Moves** (Lean, `lean/Walls.lean`, kernel). Going right in D the head reads pairs. It crosses every row of pairs `10` and `01`, turning each
into the other (`pass`), so walls between pairs stay where they are and only change type. A wall inside a pair turns the head: `11` (`turn11`), `000` (`turn000`), or
`001` (`turn001_a`, `turn001_b`, and `turn001_halt`, which is the halt). Going left in E the head turns at the first 0 out of step (`back0`) or at `11` (`back11`).
So the head sees nothing but strays when it goes right, and every wall when it goes left.

**The halt in these terms.** `110001` is `11`, gap 2, `00`, gap 1, `00`.

**The even-gap rule** (observed, `c/gaps.c`). In four runs of 1.5·10^11 steps (the real one, and three with one cell changed) A met `1100` 34,650 times after step 1,000.
The gap from that `00` to the next wall was even in all 34,644 cases where that wall is less than 78 cells away; in the other 6 it is further and was not measured. A halt needs gap 1. **If the rule always holds, the machine never halts.**

**Where it comes from** (observed). About half of the near misses could be traced back. In the common shapes the `1100` is written when the head goes left into a tape ending `1001001 10`, and
the next wall on the right is then a `11`. Such a link, between the word on the left and the type of the first wall on the right however far away, is usual in this
run but mostly not strict: `0101 0101 0011` on the left had `11` on the right 647,660 times and `00` 10,466 times. For the words behind the near misses no exception was seen.

**No proof yet.** `c/wallclose.cpp` looks for a closed set of tapes known by the lengths of the nearest few gaps on each side, capped with their parity kept. All 24 settings tried (1 to 6
gaps, caps 4 to 14) fail: 23 reach a halt that the real run does not show, and one ran out of room. So the rule depends on more than the nearest gaps.

Two more ways to look for such a set also fail (computation, 25 December 2026):

- Backwards from the halt (`c/backset.cpp`, with the words the real run shows from `c/seenwords.cpp`): collect every pattern the run must never meet. The list closes for
  all 8 settings tried (3 to 6 gaps, caps 4 to 10; 1,429 to 176,581 patterns), but each list contains the blank start, so it proves nothing.
  (A first version left the start out. It treated a written 0 and a never-visited 0 as different when stepping back, which is wrong.)
- Forwards, with whole-side counts added (`c/sideclose.cpp`: length, walls, odd gaps, ones and an alternating sum, each modulo 2, 3 or 5): all 18 settings with counts, at 3 or 4 gaps,
  reach a halt. Without counts, the shortest false route to a halt takes 30 steps with 2 gaps known (caps 12 to 30) and 62 with 3 (cap 8). With 4 gaps (caps 6 and 8) and 5 (cap 6)
  the search ran out of room with none found in the first 110 to 149 steps. Knowing longer gaps hardly helps; knowing more gaps does.

So a proof has to describe the whole list of gaps, not the nearest few.

## One trip as moves on the gap list (25 December 2026)

Take the moments when the head has just turned left: E on a 1, coming from D. Write the gaps to its left as `a, b, …` and to its right as `r, s, …`, nearest first, with `o` for a gap that ends in
a `11` wall and `z` for one that ends in `00`. Three moves make up a little over half of all turns (observed, `py/gapmoves.py`: every one of the 265,497 turns in 1.2·10^7 steps where one applies, away from the tape ends):

| before | after | when |
|---|---|---|
| `a o, b, …` ; `r, …` | `b−1, …` ; `1o, a z, r, …` | a even, b ≥ 2, r starts with a 0 |
| `a o, b, …` ; `1o, …` | `b−1, …` ; `1o, (a+1) o, …` | a even, b ≥ 2 |
| `a z, b, …` ; `1o, s, …` | `(a+3) o, b−1, …` ; `s−1, …` | a odd, b, s ≥ 2 |

So the head carries walls one at a time from left to right, and the gaps it leaves behind change by about 2. The other turns involve a gap of 1 or 2 or a tape end; the next section has them all.

**What this says about the halt.** The halt needs `o, 2z, 1z` in a row on the right. The first move could write `2z` only with a = 2. But the first two moves leave `1o` on the right, so among the three only the third can come before the first, and it leaves a ≥ 4. So these moves never write `2z`.
The dangerous neighbours come from the short gaps: `4o, 1o, 1o, …` on the left with `k z` nearest on the right is a loop of 28 steps that takes 2 off k each time. It does make `1o, 2z, 3z` (4 cases listed in the first 9·10^8 steps),
and a hand-made `1o, 2z, 1z` in the loop passes without halting.

**Any left tape** (observed). Put the head in D at the right end, blank cells to the right, and *any* tape to the left. No halt was found:

- all left tapes, read out cell by cell, until the run has read 25 cells of it (`c/anyleft.cpp`; 33,554,431 branches);
- about 368,000 random left tapes with 8 to 60 gaps, for 10^5 to 10^7 steps each (`c/randleft.cpp`). Many of them hold the halt word already.

The real run is in this position at every new right-end cell it reaches in D. So **if no left tape leads to a halt, the machine never halts**, and nothing about the old tape has to be known.
This would also explain why a changed cell could cause a halt in the trials above: the head was in the middle of a trip, so the change could spoil what that trip had written (a guess, not checked).

**Not proved.** `c/anyleft_close.cpp` looks for a closed set that allows any left tape, with 1 to 5 gaps known on each side, caps 4 to 16 and lengths kept modulo 2, 4 or 8. All 21 settings reach a halt that no real start shows.
The false routes come from forgetting: a gap that was capped, or a far gap that was dropped, comes back with the wrong length.

## The whole machine as seven moves (25 December 2026)

Look at the head only when it has just moved left in state E onto the first cell of `L` (`goL L R`), or is in state D on the first cell of `R` (`goR L R`). `L` is read from the head to the left, `R` to the right.
Then seven moves are the whole machine, short gaps included (Lean, `lean/Moves.lean`, kernel):

| | before | after |
|---|---|---|
| L1 | `goL (0 L) R` | `goR (1 L) R` |
| L2 | `goL (1 0 L) R` | `goL L (1 0 R)` |
| L3 | `goL (1 1 c L) R` | `goR L (c 0 0 R)` |
| R1 | `goR L (1 0 R)` | `goR (1 0 L) R` |
| R2 | `goR L (0 1 R)` | `goR (0 1 L) R` |
| R3 | `goR L (1 1 R)` | `goL L (1 0 R)` |
| R4 | `goR L (0 0 0 R)` | `goL L (1 0 1 R)` |
| R5 | `goR (1^j 0 1 c L) (0 0 1 R)` | `goR L (c 1^(j+5) R)` |
| halt | `goR (1^j 0 0 L) (0 0 1 R)` | |

(L1 to L3 and R1 to R5 are eight rows; R1 and R2 are one move, crossing a pair.)

- `macro_total`: from either situation the machine is at the halt row or comes back to one of the two situations. `halts_at`: the halt row halts.
- `no_halt_of_any_left`: the run from blank tape is at `goR L blank` after 7 steps, so if no left tape leads from there to a halt, the machine never halts.
- `even_gap`, `even_gap_one`, `odd_gap`: the turns on the list of gaps, for gaps of any length. `loop`: the loop at short gaps, which takes 2 off the gap on the right in 28 steps.
- `c/moves.c` runs the machine by these moves. Tape, head and state agree with the cell-by-cell run at 5·10^9 steps. In that run j is never more than 1.

**What is left to prove** is one statement: *no left tape leads from `goR L blank` to a halt*. More evidence for it: 6.4·10^10 steps from random left tapes without a halt (`c/rightwords.cpp`).

**What such a proof has to remember.** Half-way through a trip, all left cells beyond the nearest w were replaced by random ones. Done once, no halt was found for w = 8, 16, 32, 64, 128 or 256
(about 100,000 runs each), while w = 0 halted in one run of 17. Done again and again in the same run, no halt was found for w = 12, 16, 24, 32, 48 or 64 (about 50,000 runs each), and 2 of 54,000 halted for w = 8.
Changing one cell in seven on the right makes up to one run in six halt. So what matters is the right side and a few cells on the left.
`c/anyleft_push.cpp` uses that: it keeps the right side exactly, however long, and only the nearest gaps on the left. No setting closes so far. 16 settings reach a halt (a false one as far as is known), the
largest after 45 million facts; three more were stopped after up to 125 million facts without one. In the false routes that were read, a gap about 3 to 5 places to the left had been forgotten.

## Which right sides are dangerous (25 December 2026)

**Backwards from the halt.** In the seven moves a `goL` always has `1 0` first on its right, so the halt row can only be reached from `goR L (01 10 001 R)`: D crosses the pairs `01` and `10` and meets `001`. (This is the word `110001` of
`lean/HaltWord.lean`, seen from D.)

**Fresh cells.** Each time the head reaches a left cell it has never read, everything to its left is still the original tape, which may be anything. So the state is only the word on the right. Call a beginning `p` *dangerous* if for some
left tape `goR L (p …)` halts before anything beyond `p` is read. "No left tape leads to a halt" says exactly that the right side never has a dangerous beginning when `goR` stands at a fresh cell.

**The shortest dangerous beginnings** (computation, `c/badright.cpp`; left words up to 17 cells):

| cells | dangerous beginnings that contain no shorter one at the start |
|---|---|
| 3 to 5 | `001`, `1101`, `10001`, `11001` |
| 6 | none |
| 7 | `0000001`, `0001001`, `0110001`, `1011001`, `1110001`, `1111001` |
| 8 to 14 | 3, 17, 13, 32, 54, 95, 181 of them |

All of them end in `01`. Up to 7 cells the list is the same with left words of 17, 19, 21 and 23 cells. The longer rows may still grow. Of the 16,384 words of 14 cells 9,733 have no dangerous beginning.

**No finite rule in sight.** If the dangerous beginnings followed a finite automaton, right sides would fall into finitely many kinds (same kind: the same cells put in front make them dangerous). The number of kinds among words of
2, 3, …, 9 cells is 3, 5, 8, 12, 18, 28, 46, 67 (tested with up to 5 cells in front): it grows by about half with each cell. A smaller rule that holds only for the words the machine really makes is still possible.

**Searches for one.** `c/rightclose.cpp` keeps what the trip wrote on the left exactly and knows the right side by its nearest gaps, 3 to 12 of them or as many as cover 8 to 24 cells. 25 of 26 settings reach a halt (a false one as far as is known;
the program has not been checked by a second one), and the largest ran out of time.

The next section looks for a counter-type rule instead, with a quantity that the seven moves keep.

## What the seven moves keep (25 December 2026)

A quantity that never changes, or only goes one way, could exclude the dangerous right sides. None was found that does.

**Single cells: only the number of 1s modulo 3** (by hand). Give cell `i` any weight `f(i)` in any commutative group, and give the head at boundary `p` (its right-hand cell is `p`) a weight `G(p)` in the row `goL` and `H(p)` in the row `goR`.
Suppose every move keeps the sum over the 1s plus the head's weight.

- R3 gives `G(p) - H(p) = f(p+1)`, and L1 gives `G(p) - H(p) = f(p-1)`. So `f(p+1) = f(p-1)`.
- R4 gives `f(p) + f(p+2) + G(p) - H(p) = 0`, so `2f(p) + f(p+1) = 0`. Used twice: `f(p+2) = 4f(p)`, so `3f(p) = 0` and `f(p+1) = f(p)`.

So the only such quantity is (number of 1s, plus 1 if the row is `goL`) modulo 3, up to a constant and a part that depends on the head's position alone (R1, R2 and L2 move it by 2, L3 by 3, so that part is constant too). It is 2 in the real run. All seven
moves keep it. It does not help, because a halt can have any number of 1s on its left. It also excludes counters whose value is a sum of place values, such as binary ones, as kept quantities.

**Blocks of cells: the same one** (computation, `py/kept.py kept`). A weight for each block of up to 7 neighbouring cells, for blocks of up to 4 cells also by position modulo 2, 3 or 4, and for the 2 to 6 cells around the head: the only kept quantity is again
the one modulo 3. Nothing is kept modulo 2, modulo 5 or as a whole number.

**One-way quantities: none** (computation, `py/kept.py oneway`). Same kind of weights, blocks of up to 6 cells: nothing always goes down or stays and sometimes goes down.

**The right side alone: no relation** (computation, `c/freshright.c`, `py/kept.py fresh`). At a fresh left cell only the right side matters, so a useful rule would be a relation that its block counts always satisfy. Among 187,760 different right sides in the
row `goL` and 141,298 in the row `goR`, from 100,000 random left tapes each, the counts of blocks of up to 8 cells (up to 6 by position modulo 2, up to 5 modulo 3) satisfy none, except that some blocks are never met. That the blocks are missing is a fact about
these samples: `1111` is met in only about 1 of 10,000 right sides, so a rare block can look like a missing one.

What is left: a rule that is not a sum over blocks, such as one about the lengths of the gaps. The next section finds such rules.

```sh
gcc -O2 -o /tmp/fr c/freshright.c && /tmp/fr h 100000 7 | sort -u > /tmp/fresh_h.txt
python3 py/kept.py kept 4 2 2; python3 py/kept.py oneway 4 2 2; python3 py/kept.py fresh 6 1 /tmp/fresh_h.txt
```

## Length rules for the right side (25 December 2026)

Observed, not proved. Write the right side at a fresh left cell as walls (`00` or `11`) and the gaps between them (distance between neighbouring walls, so `0001` holds a gap of 1 between two `00`). Right sides that the machine can really reach obey these rules:

1. **Front.** In the row `goL` the right side starts with `1 0`, and it has either an odd gap of at least 3 up to a first wall `11`, or an even gap of at least 6 up to a first wall `00`. In the row `goR` (after the unread cell) it starts with `0 0 1 0`, and then has either
   an even gap of at least 4 up to a `11` or an odd one of at least 5 up to a `00`. In both rows a `11` comes before the first `0001` that follows.
2. **`0001`.** Between two neighbouring `11`s there is at most one `0001`. From the last `11` to it there is either one gap divisible by 4, or a gap of 10, 14, 18, … and then a gap of 3.
3. **`00001`** never occurs.
4. The last `11` before a `0001` is not the end of `1111`.
5. **`11100`**: if there is a wall before the `111`, it is a `11` and the gap from it is 5, 9, 13, …
6. **`00111`** occurs only right after a stretch between two `11`s with exactly one `00` in it, at a distance divisible by 4 from the first `11`.

**Why they matter.** The halt needs `0110001` under the head: a `11`, a gap of 2, then `0001`. Rule 2 forbids that gap. The rules speak about the moments when the head meets a new left cell, not about the moment of the halt, so they do not exclude it by themselves.

**Test on reachable right sides** (`c/gaplaw.cpp steer`): random left tapes, steered toward right sides with pieces not seen before. Rules 1 to 5 held at 99,667,772 fresh cells, with 7,466,066 `0001`s judged, and no halt came. With rule 6 added, all six held at 58,321,857 more, with 6,734,978 `0001`s.

**Do the rules keep themselves true? No.** (`c/gaplaw.cpp step`): start from a random right side that obeys the rules, reachable or not, and run to the next fresh cell. With all six rules, 9,853,194 starts gave no halt. Of the 8,886,230 that got to a fresh cell, 742,243 (8.4%) broke a rule there: the front rule 400,050 times, rule 2 45,435, rule 3 26, rule 4 851, rule 5 112,521, rule 6 183,360. The smallest example is the right side `10111` (then blank) in the row `goL`, with `1 1` to its left: one move makes it `0010111`, where the wall before `11100` is a `00`, against rule 5.

> **Correction (25 December 2026).** An earlier version of this section said that no rule was ever broken in this test. That was wrong: the program looked only at the cells the head had read, not at the whole right side. The program now checks all of it. The halt counts and the test on reachable right sides were not affected.

How the halts went away as rules were added:

| rules used | starts that got to the next fresh cell | halts on the way |
|---|---|---|
| 1 to 3 (row `goL` only) | 8,978,659 | 27 |
| 1 to 4 | 12,986,465 | 5 |
| 1 to 5 | 13,381,082 | 1 |
| 1 to 6 | 8,886,230 | 0 |

Rules 4 to 6 were found from the starts that halt: most of them share a pattern that no reachable right side showed.

**A finite machine instead of a list of rules.** Since the breaks have ever longer causes, the list of forbidden patterns keeps growing (12,698 when stopped). So we also fitted finite machines that read the gaps from the front, with gaps above 12 kept only as odd or even. Each was fitted to accept sampled reachable right sides and to refuse beginnings from which some left tape leads to a halt. None is closed under one step:

| fitted by | states | reachable right sides refused | one-step tries that leave it |
|---|---|---|---|
| merging states, first fit | 9 | 0 of 300,001 | 2% of 4,057,509, no halt |
| the same, after feeding those cases back four times | 93 | 2,235 of 300,001 | 12% of 1,261,370, no halt |
| learning states from questions | 102 | 0 of 300,001 | about 0.1% |
| the same, with exact lengths at the front | 367 | 0 of 300,001 | about 0.05% |

Repairing the leaks case by case made every machine grow, and it did not reach an end. This does not show that a closed finite machine is impossible. The fitting programs were scratch work and are not kept here.

**Why earlier searches missed this.** Rules on pieces of fixed length cannot say "divisible by 4". Sets built by the computer from pieces of 8 to 23 cells, or from 3 to 5 neighbouring gaps known modulo 4, all grew until they contained a false halt. Two larger kinds (26 cells; whole stretches between changes of wall type) were still growing when stopped.

Open: a description of the right side that keeps itself true. It needs exact lengths at the front, and lengths modulo 4 in the middle. If one is found, prove it with the list moves in `lean/Moves.lean`.

```sh
g++ -O2 -o /tmp/gaplaw c/gaplaw.cpp && /tmp/gaplaw steer 22 80 311 && /tmp/gaplaw step 80 5
```

## The complete list of right sides (26 December 2026)

Computed, not a proof. Take the right side at each fresh left cell, for every left tape. In all trips from one fresh left cell to the next that we computed, the right side never got shorter (measured to its last `1`). So the right sides that can be reached with up to a given length can be listed completely by taking both values of each new left cell, instead of sampling left tapes.

- **6,194,794 right sides have up to 38 cells, and none of them halts** before the next fresh cell. The number grows by a factor of about 1.57 per cell. That the list is complete rests on the observation that no trip shortens a right side. It was checked for every trip from a listed right side and from every word of up to 29 cells, and is not proved for longer ones that could come back.
- **Any beginning shows up almost at once.** Every beginning of 12 to 26 cells that occurs in the list of up to 32 cells already occurs in a right side with at most 2 cells more. So the beginnings of a given length are known too: 659 of 18 cells in the row `goL`, 392 in the row `goR`.
- **No exact finite rule shows.** Put two beginnings in one kind when the same cells can follow them. Looking only 2 cells ahead there are 7 kinds, 4 cells 19. Looking ahead as far as the list goes, their number roughly doubles with every 2 cells of length: 10, 19, 36, 65, 118 (beginnings of up to 6, 8, 10, 12 and 14 cells).

**Is it true that no trip makes a right side shorter?** (27 December 2026) Not proved, but tested on every word, reachable or not. `rightlist trips` runs one trip from each word of up to 29 cells (1.6 billion trips): none is shorter afterwards. A search that changes long words step by step to break the claim (2.7 billion trips, up to 200 cells) found no exception either.

*Why there is no short proof yet.* Only a wall `11` at the very end of the tape moves the last `1` inward for longer than one move, by one cell, when the head turns there. The natural proof would say that this happens at most once before the last `1` moves out again, which is enough, since the new left cell adds a cell. That is true for all words of up to 28 cells, and **false** at 29: from `01011101110101100110110011111` in the row `goL`, with a `0` as the new left cell, the last `1` moves in twice. In the 6 such trips at 29 cells, and in all the longer ones the search found, the head was then still at least 25 cells from the new left cell, and the last `1` moved out again on the way. Between the two moves there is a long irregular run. A weighted count of short pieces of the tape (up to 4 cells) that never falls does not exist either (linear programming).

**Can a coarser set close?** `rightlist group` groups the beginnings by what can follow in the next 6 cells and by the last `H` gaps (exact up to a limit, then modulo 4), and reads the groups as an automaton. It tries every word of up to `LEN` cells that the automaton accepts for one trip, adds the results the automaton refuses, and repeats.

| gaps remembered | beginnings up to | words up to | rounds | result |
|---|---|---|---|---|
| 1 | 28 | 30 | 6 | false halt |
| 2 | 28 | 26 | 5 | nothing new, but 14% of the words still leak |
| 2 | 32 | 32 | 18 | nothing new, but 7% of the words still leak |
| 2 | 34 | 34 | 9 | false halt |
| 3 | 34 | 34 | 17 | nothing new, but 15% of the words still leak |

A false halt is a halt from a word that the automaton accepts but that is not reachable as far as the list shows. The leaks that remain sit deeper than the beginnings used. Remembering one more gap only moves the false halt to longer words, so 3 gaps are not a hopeful sign either. This speaks against a finite automaton of this kind, but does not exclude other finite descriptions.

**What this leaves.** The rules of the section above must come from a relation between the gaps that no bounded memory holds. The complete list is the place to look for it, because it shows what is impossible and not only what was not seen.

```sh
g++ -O2 -o /tmp/rightlist c/rightlist.cpp && /tmp/rightlist list 38 && for p in 0 1 2 3; do /tmp/rightlist trips 29 $p; done && /tmp/rightlist group 36 34 6 34 2 12
```

## An automaton for the right side, with the left side kept exactly (27 December 2026)

The earlier searches for a closed set forget part of the left side. That is not needed: if a finite automaton reads the right side from the far end towards the head and only its state is kept,
the left sides that occur with each state form a regular language, which can be computed without any loss. This would settle the machine if some automaton gave a set without a halt, and it asks for the most favourable form of such a proof.

**It needs at least 14 states** (computation, checked by a second program). Suppose the run reaches a tape whose right side ends in a word u at the far end, and the same tape with v in place of u halts. Then u and v need different states.
`c/rightsplit.cpp` finds 14 words of up to 9 cells for which this happens in all 91 pairs. The list is [`data/rightsplit.txt`](data/rightsplit.txt), one run for each pair, and `py/rightsplit.py` replays all of them.
The largest set found grows with the length of the words: 11 words of up to 7 cells, 13 of up to 8, 14 of up to 9. For 10 cells the search found 13, but there it had few tries for each pair.

**None found with 14 to 24 states** (`c/rightauto.cpp`). A random search over 5.2 million automata (N = 14, 16, 20 and 24) found no closed set. In the best ones a false halt appears after 48 to 60 rounds of the computation. This is a sample, not a complete search.

**Is there a reason why no automaton can work?** Not found. An endless family of words that all need different states would show it. For 44 families u v^k that the machine can really build on the far side (v of up to 6 cells, k = 0..8),
tests with 6,000 tries for each pair gave no conflict within a family, except for `10` against `1001`. So long repeated stretches do not cause the trouble, and the conflicts come from irregular words.

```sh
g++ -O3 -o /tmp/rightsplit c/rightsplit.cpp && /tmp/rightsplit 9 95 3 > /tmp/w.txt; python3 py/rightsplit.py < data/rightsplit.txt
g++ -O3 -march=native -o /tmp/rightauto c/rightauto.cpp && /tmp/rightauto 16 9 40 0.3
```

## Pages

- [`pages/holdouts/1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/explainer.html`](../../pages/holdouts/1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/explainer.html)
- [`pages/holdouts/1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/proof-status.html`](../../pages/holdouts/1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/lean/check.sh
python3 holdouts/1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/py/leftcounter.py 1000000000
```

## 10^13 steps in Lean (27 December 2026)

`runs_long` (`lean/Run13.lean`): **the machine makes 10^13 steps from blank tape without halting.** Until now this rested on the C program `c/blockhunt.c`; Lean's own bound was 10^9.

The simulator is `tools/lean/TM/BlockTable.lean` and works for any machine. The tape is cut into blocks of 16 cells, and a table says for every block, side and state how the head leaves the block again. Each entry comes from a run inside the
block that brings its own proof. The machine leaves nearly all of its tape behind for good, so blocks far behind the head are forgotten: the statements say "for some tape there", and a run that wanted such a block back would stop
and prove nothing. A block visit takes on average 16 steps here, and Lean makes about 10^9 steps a second.

The run is cut at ten places, one shortly after each multiple of 10^12 steps, so that the parts can be checked side by side. `c/parts.cpp` finds the places and picks those from which the head later goes back least; `py/parts.py` writes them to
`lean/Place1.lean` and so on. Neither is trusted: Lean checks that each place leads to the next.

This is evaluated by compiled code (`native_decide`), and it says nothing about later steps.

```sh
g++ -O3 -march=native -o /tmp/parts c/parts.cpp && mkdir -p /tmp/places && /tmp/parts 1e12 10 /tmp/places   # about 2 hours; goes on where it stopped
python3 py/parts.py /tmp/places
lean/check_long.sh                                                                                         # ten parts of about 20 minutes, 3 at a time
```
