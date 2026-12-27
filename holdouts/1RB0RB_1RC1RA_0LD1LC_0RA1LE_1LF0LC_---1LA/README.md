# 1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA

bbchallenge id 25821. A six-state holdout of BB(6), sixth of the family of six starting `1RB0RB` (holdout indices
31–36). **Open.** The tape is a row of blocks of 1s separated by single 0s. At the right end a block of
words `111110` grows by two cells per round trip of the head. Left of it lies a *zone* of about a hundred cells that
every round trip rewrites: a pass coming from the right end cuts each block of three or more 1s in two and stops at
the first block of length 1. How deep the passes reach behaves like a counter, deeper passes being rarer and rarer.
The machine can halt only when a pass gets through everything and meets a block of length 1 at the very left end
of the tape. No halt in 5·10^11 steps; Lean proves none in the first 5.5·10^27 (`blank_runs_shield`). A pass reached the left end for the first time since step 5,043 near step
3.3·10^11; it did not halt. It left 134,619 pairs `10 1110` behind, which passes cannot cross, and a new zone started
at the right end.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RB |
| B | 1RC | 1RA |
| C | 0LD | 1LC |
| D | 0RA | 1LE |
| E | 1LF | 0LC |
| F | --- | 1LA |

Relatives: `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` (50378), `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA` (73071)
and `1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB` (117020, states renamed) have the same right sweep, the same pass and
the same block of `111110` words; the first two differ from each other in one transition, the third is the second with
its states renamed and another start state, and all three have another table for the pass (it stands on separators in
state D or E, here in state C).
They are different machines and separate halting questions. Machines 31 to 33 of the family share `A = 1RB 0RB` and
the plan "a pass from the right end that stops at a block of a certain kind; a halt only at the leftmost block", with
other passes.

## What it does

**Where it can halt** (a hand argument from the table). The only halting transition is F on 0. F is entered only from
E on 0, E only from D on 1 and D only from C on 0, all moving left, so a halt is exactly `0 0 1 C> 0`: the pass on a
separator, a block of length 1 left of it, and two 0s left of that.
Lean proves that this pattern halts (`halt_pass`, three steps). At all the snapshots below the 0s inside the tape
are single (observed, not proved; two 0s were seen only at the two ends of the tape), so the pattern can only form
at the left end: **a pass must reach the leftmost block while that block has length 1.**

**The pass** (`lean/Rules.lean`, all lengths, any surrounding tape). The pass moves left in state C from
separator to separator.

| left of the separator | what happens | theorem |
|---|---|---|
| a block of length k+3 | it is cut into k+1 and 1, the pass goes on | `pass_split` |
| a block of length 1, a 1 two cells further left | the separator left of the block is filled, F turns the head around | `pass_stop` |
| a block of length 1, then `0 0` | F reads 0: **halt** | `halt_pass` |

At the snapshots every block is odd except the leftmost one and the unfinished word at the right end, so the
pass does not meet a block of length 2.

**The block of words.** The pass crosses n words `111110` in 6n steps, turning each into `1110 10` and staying in
state C (`cross_left`); the sweep back in state A turns them into `111110` again, read one cell later
(`cross_right`). Both are proved for every n and every surrounding tape, so *these two crossings* do not depend on
the length of the block. Call a *trigger* a step at which the head visits a new cell on the right in state
C; the tape is then `REST (111110)^n 11111` with the head right of it, and the block gains a word
every three triggers.

**Arrivals at the left end** (real machine, `c/reduced.c` with nothing cut). The left end of the tape moves only
when a pass crosses the whole zone:

| trigger | step of the last new cell | what was seen |
|---|---|---|
| 1, 2, 3, 6, 27 | 13 to 1,464 | the tape is still short |
| 51 | 5,043 | five new cells; the zone goes on beside the left end |
| 403,962 | between 3.25·10^11 and 3.30·10^11 | five new cells; the sweep back leaves the 134,619 words of the block as `1110 10` instead of restoring them, and **a new zone and a new block of `111110` words start at the right end** |

The arrival at trigger 403,962 was predicted by the reduced system and by the zone run alone (below) before the real
machine got there; the blocks at the left end afterwards are the predicted ones. Since then the tape is `W (10 1110)^a
Z (111110)^n`: the old zone `W`, the stranded block, a new zone `Z` and the new growing block. The stranded block is
made of blocks of lengths 1 and 3, and a block of length 1 stops a pass (`pass_stop`): the passes of the new zone
cannot cross it, they can only use it up from the right. The same thing is seen at the start of the run, where a block
`(1 3)^9` left of the zone at step 10^4 is gone at step 6·10^7. The stranded block has 134,619 pairs at step
3.3·10^11, 134,617 at 4·10^11 and 134,615 at 5·10^11, and `W` has not changed: `W` is shielded until the block is used
up.

Block lengths at some triggers (`c/snap.c`; `(5)^n` is n words, the first number of each line is the step):

    1,000,595        4 3 1 1 3 3 5 1 5 (1 3)^5 3 3 (1)^4 3 9 3 (1)^3 5 5 1 7 (5)^232 4
    1,000,058,399    4 3 1 1 3 3 5 (1)^3 3 1 (3)^3 5 3 1 3 (1)^5 5 3 1 3 1 3 7 7 (1)^3 3 (5)^7451 4
    325,000,618,367  4 5 7 5 (3)^4 5 7 3 3 5 1 3 1 3 3 1 3 9 (1)^3 3 5 1 7 (5)^134368 4
    330,000,028,864  2 1 1 5 5 3 7 3 1 3 5 7 3 1 3 3 1 5 1 3 (1)^3 3 1 1 5 1 1 3 9 1 5 (1 3)^134619 3 3 1 5 (1)^4 5 5 1 7 5 1 3 1 (1 3)^4 (1)^3 3 9 1 (5)^14336 4

**The reduced system** (`c/reduced.c`). Because the two crossings do not depend on n, one expects that deleting
words from the block at a trigger does not change what happens to `REST`. This is *not proved*: a round trip
consists of several partial passes, and nothing here excludes other ways of entering the block. It was checked by
running the real machine next to the reduced one for 20,000 triggers (`resetsim ... check`, from the folder of
`1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC`): (796,191,914 steps) the runs agree at every trigger except the arrival
of trigger 51, where `REST` differs (123 cells against 99). With the block cut to 10 words at every trigger
a trigger costs about 150 steps instead of a walk over the whole tape, and the reduced run goes far beyond the
real one:

| reduced run | result |
|---|---|
| started from the real configuration of trigger 1,000 |  |
| deepest pass, cells from the left end of the tape | 95 (trigger 1,003), 71 (1,039), 57 (1,807), 45 (4,963), 33 (9,163), 27 (38,395), 9 (40,975) |
| trigger 403,962 | arrival at the left end, five new cells, no halt (the real machine does the same) |

The real machine reached trigger 403,962 near step 3.3·10^11. Beyond this arrival the reduced run says nothing about
the machine: it strands a block of 10 pairs where the real machine strands 134,619, and that block is used up, not
crossed, so its length matters. (In the reduced run the 10 pairs are soon gone and a pass reaches the left end again
at trigger 509,436,585, without a halt.)

**The zone alone** (`c/zone.c`). The leftmost zone can be run by itself: `REST` followed by twelve words, a pass
arriving on the last separator, until the head leaves on the right; the cells left of the words are the next `REST`.
Started from the real `REST` of trigger 100, this model reaches the left end in its tick 403,863, which is trigger
403,962, and the head then sweeps back in another phase, leaving the words as `1110 10`: what the real machine does.
The model stops there, because its tape has only twelve words and the head is not back in the usual state at their
end.

## The XOR sweep and the zone orbit (Lean, every length)

Read in pairs (`11` = 1, `01` = 0), the tape at a turn at the right end is a binary word whose last letter is the
pair under the head. `lean/Bits.lean` proves that one round trip of the head is exactly one **XOR sweep** of that word
(`mstep_ok`, for every word with a `00`; `4d + 14` steps, `d` the distance of the `00` from the head):

* find the rightmost `00`;
* flip the letter just left of it;
* replace every letter right of it by the XOR of itself and its right neighbour;
* append `11` at the right end.

A `00` only at the very left end of the word halts the machine (`mstep_halt`), and a word without `00` is a *reset*,
the pass running off the left end, which the pass machine of `lean/Sweep.lean` handles. So **a halt needs a pass that
reaches the left end of the tape**, now proved. The machine-independent facts are in `lean/Xor.lean`, the same file in
the folders of the four machines with this block:

| lemma | what it says |
|---|---|
| `zone_step` | **the leftmost-zone reduction.** The block of `111110` words is the word `110110…` at the head end of the reversed word (`blk`). For every length of the block, the sweep does to the rest of the word what the sweep of `pat n :: Z` does: the length enters only mod 3, through one letter. This is the model of `c/zone.c`, proved |
| `swr_append_ok` | a sweep that finds its `00` before a stretch of the word leaves that stretch untouched: a zone further left is **frozen** |
| `swr_halt_snoc` | a `00` at the very end of a prefix flips only the next letter |
| `swr_split` | a sweep through a stretch without `00` turns it into its XOR differences; what it does beyond depends only on the stretch's last letter (**pass-through**) |
| `xd_append` | the light cone: the XOR differences over a suffix depend only on that suffix |

`lean/Zone.lean` turns this into the **zone orbit**: a state `(n, Z, rest)` keeps only the count `n` of the block and
the rest of the word `Z`. `halts_iff_zone`: **the machine halts from blank tape iff the zone orbit halts.** Unlike the
reduced system of `c/reduced.c`, which cut the block to ten words, this one drops the block completely and is proved.
A sweep now costs the depth of its pass, not the length of the tape, so `lean/ZoneRun.lean` (compiled evaluation) runs
3·10^7 steps of the orbit: **no halt in the first 1.7·10^15 steps** (`blank_runs_zone`).

### Two zones

At zone step 3·10^7 (`lean/DumpState.lean` writes the state) the reversed word is: the block (n = 29,596,028),
a new zone of about 76 letters, the stranded block of 403,835 letters of period 3, and the old zone, the
last 63 letters (the leftmost cells of the tape).

Here the stranded block is `010 010 …` (pairs `10 1110` on the tape): it has a `00` every three letters. By
`swr_append_ok` every sweep stops at the first of them or before, so **the old zone is frozen, and the machine cannot
halt, until the new zone has eaten the whole block** (the sweep that stops at the block's first `00` flips the letter
after it and eats the block one letter at a time from the right). In 3·10^10 more sweeps of the zone orbit (`c/xs.c` in
the folder of `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA`, trusted) the deepest sweep stopped 105 letters from the head, about 29 letters into the block: the depth records
come at sweeps 3.7·10^6 (73), 2·10^7 (79), 5.4·10^8 (91), 1.3·10^9 (97), 7.9·10^9 (104) and 2.2·10^10 (105). At about
ten letters per factor of 10 the block of 403,835 letters lasts for about 10^40000 sweeps (an extrapolation).

## The cascade and the shield (Lean, every length)

`lean/Cascade.lean`, the same file in the folders of the four machines with this block, recasts the sweep. Keep the
word `Z` of the zone orbit as a row of one-bit cells, cell 0 next to the block of words. A sweep is an *event* that
enters at cell 0 and travels away from the block: `P c` (the sweep arrives carrying the letter `c`; at cell 0 that is
the block's letter `pat n`) or `F` (the sweep stopped just before this cell and flips it). Every cell does the same
thing with its own bit `x`:

| event | `x = 0` | `x = 1` |
|---|---|---|
| `F` | `x` becomes 1, nothing goes on | `x` becomes 0, nothing goes on |
| `P 0` | `F` goes on (the `00` is here) | `P 1` goes on |
| `P 1` | `P 0` goes on, `x` becomes 1 | `P 1` goes on, `x` becomes 0 |

One sweep is exactly one such event (`swr_feed_ok`): it dies inside the word, which is then the new word, or it
leaves the last cell, as `F` a halt (`swr_feed_halt`) and as `P` a reset (`swr_feed_reset`). What a cell's bit does
depends on the event only, never on the bit (`cell_bit`: `F` and `P 1` toggle it, `P 0` leaves it). Hence a row of
`m` cells fed `2^m` copies of any list of events is back where it started (`run_rep_pow`), and the first `m` cells
of the zone orbit are periodic, with a period dividing `3 · 2^m` (`zone_period`). Each cell sees only what the cells
nearer the block let through, so the word is a cascade: the new zone drives the stranded block, which drives the old
zone. `never_halts_of_quiet` (`lean/ZoneCascade.lean`): if nothing leaves the word during `3 · 2^|Z|` sweeps from a
state of the zone orbit, nothing ever does and the machine never halts.

`lean/Shield.lean` turns the frozen old zone into a bound. An event that reaches the untouched part of the stranded
block dies within five of its cells and changes nothing beyond them (`sb_stop`, all three phases, all three events),
so a row made of anything, then `5k` cells of the block, then anything, fed at most `k` events lets nothing out
(`shield`). The block has 403,835 = 5 · 80,767 cells, so the word lets nothing out, and the machine cannot halt,
until the new zone has sent 80,767 events into the block. The first 96 cells (the new zone and the first 20 cells
of the block) are periodic: by compiled evaluation at zone step 3·10^7 (`zone96`, with `per`, the period computed by
doubling, proved right by `per_run`) they are back after `3 · 2^44 ≈ 5.3·10^13` sweeps and let 42,405 events through
per period, fewer than the 80,763 that the remaining 403,815 cells of the block need. Each sweep costs at least `4n`
steps with `n` the growing block count: **no halt in the first 5.5·10^27 steps** (`blank_runs_shield`). The bound counts only the events into the block; it
does not use that most events die in cells already eaten, which is why the extrapolation above is so much larger.

## Windows of the cascade (Lean and C, the whole word)

The cascade can be run a whole period at a time. By `cell_bit` a cell is back to its bit after a list of events `W`
or after `W ++ W`, so the events that enter cell `m` during the first `3 · 2^d` sweeps can be built cell by cell
without running the sweeps: `W_0` is the block's three letters, `W_(m+1)` is cell `m` applied to `W_m`, twice when
its bit is not back after once, and `d` counts the cells that needed two passes. `W_m` run once through the rest of
the word is then, in order, every event that reaches each later cell in those `3 · 2^d` sweeps, and every event
that leaves the word. Nothing is assumed about the zones or the stranded block. The window doubles at about two
cells in five, while the work grows by about 7% per cell, so the reach in sweeps grows like the fourth power of the
work.

| result | level | where |
|---|---|---|
| the method: `m` cells fed `r · 2^d` copies of `W` are back where they started and let through `r` copies of what `wfold` computes; if that, run through the rest of the word, lets nothing out, nothing leaves the word in the first `3 · 2^d` sweeps | kernel | `wfold_run`, `window_quiet`, `window_of_check`, `lean/Window.lean` |
| at zone step 3·10^7, cut after 138 cells: `d = 66` and nothing leaves the word, so no halt and no reset in the next `3 · 2^66` sweeps; every sweep takes at least `4n` steps, so **no halt in the first 1.4·10^40 steps from blank tape** | native | `window_runs`, `blank_runs_window`, `lean/WindowRun.lean` |
| the same with four events to a byte and eight cells at a time by a table that the check itself compares with the definition; the last stream is fed several times to the rest of the word (`N` rounds) | kernel | `stage_ok`, `drains_ok`, `packed_quiet`, `lean/PackedWindow.lean` |
| at zone step 3·10^6, cut after 192 cells, 16 rounds: nothing leaves the word in the next `3 · 2^95` sweeps, so **no halt in the first 2.8·10^58 steps from blank tape** (about 11 minutes, 5 GB) | native | `packed_runs`, `blank_runs_packed`, `lean/PackedRun.lean` |
| cut after 170 cells: `d = 81`, nothing leaves the word in the next `3 · 2^81` ≈ 7.3·10^24 sweeps (about 1·10^50 steps from blank tape) | trusted | `c/window.c` in the folder of `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` |
| the window run agrees with the sweep-by-sweep run of `c/window.c check` (the number of events reaching every cut, over `3 · 2^29` sweeps), and on random words with `c/xs.c` on the first event that leaves | trusted | `c/window.c` |

**What the windows show.** Nothing has reached the old zone: in every window up to `3 · 2^81` sweeps the events
that enter the stranded block all die in it (as `sb_stop` says they must on untouched block). The *front*, the
deepest cell any event reaches in the window, moves steadily with the logarithm of the time: from cut 103 at
`d = 30` to cut 267 at `d = 81`, about **3.3 cells per doubling of the window** (a least-squares fit over
`d = 30 … 81`; the three other machines, whose stranded block lets the background through, show the same
speed). At that speed the front reaches the old zone, 403,835 cells further on, at `d` ≈ 122,000. This is the
quantitative form of the shield: the old zone is safe for about `3 · 2^122,000` sweeps if the speed holds, and
the speed is measured, not proved.

## Status

Open. Proved in Lean (kernel): the halting pattern, the pass over a block and its stop, the two crossings of the
block of words; one round trip of the head is one XOR sweep of the word read in pairs, and a halt needs a pass that
reaches the left end (`mstep_ok`, `mstep_halt`); the length of the block of words does not matter beyond mod 3
(`zone_step`); the machine halts iff the zone orbit halts (`halts_iff_zone`). Compiled evaluation: no halt in the
first 1.7·10^15 steps. Proved in Lean, with one compiled evaluation: the zone orbit is a cascade of one-bit cells,
periodic on every prefix of its word; the stranded block stops every event within five cells, so the old zone is
frozen until the new zone has sent 80,767 events into it, which takes more than 5.3·10^13 sweeps: **no halt in the first
5.5·10^27 steps**. Compiled evaluation by windows of the cascade, on packed streams (`lean/PackedRun.lean`): **no halt in the first 2.8·10^58 steps**. Nothing is known that keeps the leftmost block from
being a lone 1 when a pass arrives, and nothing that forces it.

## What is proved

| result | level | where |
|---|---|---|
| halts exactly when F reads 0 | kernel | `step_none_iff`, `lean/Blank.lean` |
| no halt in 10^4 / 10^7 steps | kernel / native | `blank_runs_kernel`, `blank_runs_native` |
| the halting pattern `0 0 1 C> 0` | kernel | `halt_pass`, `lean/Rules.lean` |
| the pass over a block and its stop, all lengths, any context | kernel | `pass_split`, `pass_stop`; generated by `py/gen_rules.py` |
| the crossings of `(111110)^n`, all n, any context | kernel | `cross_left`, `cross_right` |
| no halt in 5·10^11 steps; the arrivals at the left end and the stranded block | trusted | `c/snap.c`, `c/reduced.c` |
| the reduced system: the arrival at the left end at trigger 403,962, before the real machine got there | trusted (cutting whole words keeps the block length mod 3, so between arrivals the cut is exact by `zone_step`) | `c/reduced.c` |
| the leftmost zone alone: reaches the left end at trigger 403,962 and leaves the blocks seen in the real tape | a model, checked at the real arrivals | `c/zone.c` |
| one round trip at the right end is one XOR sweep of the word (rightmost `00`, flip, XOR differences, `11`); a halt needs a `00` only at the left end | kernel | `mstep_ok`, `mstep_halt`, `lean/Bits.lean` |
| the zone reduction: the block of words enters only through its length mod 3; frozen zones; pass-through | kernel | `zone_step`, `swr_append_ok`, `swr_split`, `xd_append`, `lean/Xor.lean` |
| the machine halts iff the zone orbit halts | kernel | `halts_iff_zone`, `lean/Zone.lean` |
| no halt in the first 1.7·10^15 steps (3·10^7 steps of the zone orbit) | native | `zone_runs`, `blank_runs_zone`, `lean/ZoneRun.lean` |
| two zones: the stranded block (403,835 letters, a 00 every three) shields the old zone until the new zone has eaten it; in 3·10^10 more sweeps of the orbit the new zone ate about 29 letters of it, no halt | trusted | `c/xs.c`, `c/z1.c` in the folder of `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA`, from `lean/DumpState.lean` |
| one sweep is one event fed to a cascade of identical one-bit cells; a halt or a reset when the event leaves the last cell | kernel | `swr_feed_ok`, `swr_feed_halt`, `swr_feed_reset`, `lean/Cascade.lean` |
| a cell's bit changes by the event only; the first `m` cells of the zone orbit are periodic with a period dividing `3 · 2^m`; quiet for one period means quiet forever | kernel | `cell_bit`, `run_rep_pow`, `zone_period`, `never_of_quiet`, `lean/Cascade.lean` |
| if nothing leaves the word during `3 · 2^|Z|` sweeps from a state of the zone orbit, the machine never halts | kernel | `never_halts_of_quiet`, `lean/ZoneCascade.lean` |
| the stranded block stops every event within five cells; `5k` cells of it let nothing out for `k` events | kernel | `sb_stop`, `shield`, `lean/Shield.lean` |
| at zone step 3·10^7 the first 96 cells have period `3 · 2^44` sweeps and send 42,405 events per period further into the block | native | `zone96`, `per_run`, `lean/Shield.lean` |
| **no halt in the first 5.5·10^27 steps** | native | `blank_runs_shield`, `lean/Shield.lean` |
| one period at a time: the window method (`wfold`) | kernel | `wfold_run`, `window_quiet`, `window_of_check`, `lean/Window.lean` |
| nothing leaves the word for `3 · 2^66` sweeps from zone step 3·10^7; no halt in the first 1.4·10^40 steps | native | `window_runs`, `blank_runs_window`, `lean/WindowRun.lean` |
| nothing leaves the word for `3 · 2^95` sweeps from zone step 3·10^6; no halt in the first 2.8·10^58 steps | native | `packed_runs`, `blank_runs_packed`, `lean/PackedRun.lean` |
| nothing leaves the word for `3 · 2^81` sweeps (cut after 170 cells); the front moves about 3.3 cells per doubling | trusted | `c/window.c`, `c/passtimes.c` in the folder of `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` |

### Exact reduction (Lean)

Reading the tape in pairs (`11` = 1, `01` = 0), `lean/Sweep.lean` defines a macro step `mstep` on binary words and proves it sound for every word; `lean/Reduce.lean` proves `halts_iff : HaltsFromBlank ↔ ∃ k, HaltsAt k`, i.e. the machine halts from blank tape iff the macro orbit halts. Unlike the reduced system above, this reduction is proved. `py/passmachine.py` is a Python transcription of `mstep` checked against direct simulation.

| result | level | where |
|---|---|---|
| The macro machine | kernel | `scan_sound`, `apass_sound`, `rawRun_sound`, `mstep_sound`, `lean/Sweep.lean` |
| Halting is exactly a question about the orbit | kernel | `orbT_sound`, `halts_iff`, `lean/Reduce.lean` |
| No halt in the first 4·10^8 steps | native | `orbit_runs`, `blank_runs_orbit`, `lean/OrbitRun.lean` |

## For later

* Why the front moves about 3.3 cells per doubling and the background events about 1.35 per doubling (*Windows of
  the cascade*): a proof of either speed, even as a bound, would turn the extrapolations into theorems. And what
  happens when the front reaches the old zone.
* Formalize the two-zone argument (the old zone moves as if alone while the stranded block lasts) as a theorem about
  the zone orbit; today it is a hand argument from `swr_append_ok`, `swr_split` and `xd_append`.
* The zone as a counter: a law for the depth of the passes and for what an arrival at the left end does to the
  leftmost blocks.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA/lean/check.sh
gcc -O2 -o snap holdouts/1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA/c/snap.c && ./snap 1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA 1e6 1e9
gcc -O2 -o reduced holdouts/1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA/c/reduced.c
./reduced 1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA C 11111 10 12000 1e18        # the real machine: arrivals at the left end
./reduced 1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA C 11111 10 6e8 1000    # the reduced system
gcc -O2 -o zone holdouts/1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA/c/zone.c && ./zone 1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA C C 11111 100 1e6 quiet    # the zone alone
(cd holdouts/1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA/lean && LEAN_PATH=$LEANLIB:../../../tools/lean/out:out lean DumpState.lean > /tmp/state.txt)    # after check.sh
gcc -O2 -o xs holdouts/1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA/c/xs.c && ./xs /tmp/state.txt 3e10 1000    # the zone orbit, 3·10^10 more sweeps
gcc -O2 -o z1 holdouts/1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA/c/z1.c && ./z1 /tmp/state.txt    # the old zone alone while the stranded block lasts
gcc -O2 -o window holdouts/1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA/c/window.c && ./window /tmp/state.txt 170 timeline    # windows of the cascade, CAP=2.3e9 for this cut
./window /tmp/state.txt 56 check 1610612736    # against the sweep-by-sweep run
tools/lean/check_native.sh holdouts/1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA/lean "Machine.lean Blank.lean Rules.lean Sweep.lean Reduce.lean Xor.lean Bits.lean Zone.lean Cascade.lean ZoneCascade.lean Window.lean PackedWindow.lean" PackedRun.lean    # the long run: about 11 minutes, 5 GB
```

## Pages

- [`pages/holdouts/1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA/explainer.html`](../../pages/holdouts/1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA/explainer.html)
- [`pages/holdouts/1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA/proof-status.html`](../../pages/holdouts/1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA/proof-status.html)
