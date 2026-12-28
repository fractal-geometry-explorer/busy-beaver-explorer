# The stack model, one pass as one map (15 December 2026)

This note rebuilds the region-by-region plan of [NOTES.md](NOTES.md) on top of DeepMind's stack reduction for this
machine (`google-deepmind/cryptids`, `BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC.lean`,
kernel-checked there, compiled here earlier as part of PR 56). In that model the left-end turn, the crossing of the run
list and every front phase are all one rule set, and one whole trip of the head is a single finite-state map on a word.
What is left for a proof is one statement about that word.

## The model

The tape is always runs of 1s separated by single 0s, read as two stacks of numbers:

- `L`, the runs left of the head, nearest first; entry `a` is the run `1^(a+1) 0`;
- `M`, the cells right of the head, nearest first; entry `u` is `1^u 0` (so `u = 0` is a bare 0), then `0^inf`.

The head is in one of three modes (a fourth, AR, is only a step inside BR). The rules, with the names of the Lean
theorems, as list operations (`c` is the top of `M`, always at least 1 in FL and EL):

| mode | case | result | Lean |
|---|---|---|---|
| BR | top `t >= 2` | FL, `M = 1, t-2, ...` | `step_BR_add_two` |
| BR | `1, u, ...` | BR, push `u+1` on `L` | `step_BR_one_cons` |
| BR | `0, c>=1, ...` | EL, `L` top + 1 | `step_BR_zero_succ` |
| BR | `0, 0, 0, ...` | FL, `M = 1, ...`, `L` top + 1 | `step_BR_zero_zero_zero` |
| BR | `0, 0, c>=1` | **halt** (B> 0 0 1) | `step_BR_zero_zero_succ_halt` |
| FL | `L` empty | BR with `L = [c]`, `c` popped | `step_FL_nil` |
| FL | `L` top 0 | **halt** (F reads 1 with 0 on its left) | `step_FL_zero` |
| FL | `L` top 1 | FL, pop, `M` top + 3 | `step_FL_one` |
| FL | `L` top `a+2` | EL with `a`, `M` top + 2 | `step_FL_add_two` |
| EL | `L` top 0 / 1 | FL, pop, push 1 / 2 | `step_EL_zero`, `step_EL_one` |
| EL | `L` top `a+2` | EL with `a`, push 1 | `step_EL_add_two` |

From blank tape the machine reaches EL with `L = [1]`, `M = [1, 3]` after 22 steps (`init_reaches_stack_system`).
`py/stack.py check N` replays the model against the raw machine cell for cell (3,000 macro steps checked; the Lean
file proves it for all).

## Two facts that follow at once

1. **Every left sweep runs to the left end.** No FL or EL rule turns right except at `L` empty. So `L` is emptied and
   rebuilt on every trip, and the configuration at the start of a trip is just `(c, M)`: BR at the left end with
   `L = [c]`.
2. **The F route to a halt is impossible.** Invariant: in BR and FL every entry of `L` is at least 1 (in EL every entry
   below the top). BR pushes `u+1 >= 1`, the trip starts with `[c]`, `c >= 1`, and `inc1` is only ever applied to a
   non-empty `L` (BR never has `L` empty). FL and EL only lower the top entry they are working on and then pop it. So
   FL never meets a top 0, and **the machine halts if and only if BR meets `0, 0, c>=1` on `M`.**

## One pass is one map

Write a trip as `(c, M) -> (c', M')`. BR crosses pairs `(1, u)` of `M` from the top, making the run list
`a_1 = c, a_2 = u_1 + 1, ..., a_k`, and stops at the first pair start other than 1 (cases A: `t >= 2`; B: `0, c>=1`;
C: `0, 0, 0`, which also covers the blank end; H: `0, 0, c>=1`, the halt). The sweep back then writes, left to right:

- for each `a_i >= 2` the block `fl_block(a_i)` (`a` even: `a/2` ones; `a` odd: `2` then `(a-3)/2` ones), whose first
  entry is raised by 2 if the run before it was `>= 2`, or by 3 for each run of 2 (`a = 1`) just before it;
- then the turn: A writes `1, t-2` (the 1 raised as above); C writes `1`; B writes the block of the last run plus one,
  as if it were 2 longer, and then `c`;
- then the rest of `M`, unchanged. `c'` is the first entry written.

That is `pass_map` in `py/stack.py`: a left-to-right finite-state transducer with one element of delay. It agrees with
the rules on 3,000 real trips and on 200,000 random words (`python3 py/stack.py passes`).

## What the words look like

`decode/stacksim.c` runs the model (10^9 macro steps, 80,212 trips, in 2 s; largest entry 8). With `X = 1 3` (the word
`10 1110`, s rotated) and `Y = 1 4` (s followed by the separator 1), a trip-start word is long runs of `X` cut by short
separators:

    c=1 (13)^113 3 1 (13)^9 1 4 (13)^61 1 4 (13)^30 1 4 (13)^14 1 4 ... (13)^2 2 1 4 1 4 ... 1 4 13

Separators between runs of at least two `X`, counted over 26,700 trip starts: `14` 2,850,001 times (the plain run
separator); the front phases `31` 16,860, `11` 16,708, `1` 16,668, `3` 15,638; then `2`, `4`, `3114`, `11314`, `1114`,
`0`, `1411`, `141331314`, `14133`, `31314` (765 to 1,309 each); then about 50 rare kinds (fronts meeting), such as
`32`, `12`, `16`, `33`, `10`. A front moves through the 4-trip cycle `3 1 -> 1 1 -> 3 -> 1 -> 3 1`, one `X` from
the run on its right to the run on its left every two trips, and crosses a `1 4` when the right run is used up.

Zeros (the only way to a halt) are rare and always in the same place: in every sampled word, each 0 inside `M` sits in `3 0 1` (or, a few
times, `1 0 1`); every 2 sits in `3 2 1` or `1 2 1`. BR reads a 0 at a pair start only at the blank end or in front of
a 1 (case B), never in front of another 0.

## What does not close

A closed language would prove the machine runs forever. `decode/window_closure.py` checks a k-window language of
trip-start words exactly under `pass_map` (product of the window automaton and the transducer, all paths) and adds
the new windows until nothing changes. Started from the windows of real words, it never closes: for k = 5 to 8 (and
5 to 7 with the parity of the position added) a word with `0 0` and then a nonzero entry, a halt, appears after 20 to
33 rounds; for k = 4 the entries grow past 9 after 13 rounds. Even the windows of all 80,212 real words (228 for k = 5,
375 for k = 6) are not closed: one pass adds 96 and 140 new ones.

The leak is always the same: a turn of case A leaves `t-2` below a new 1, the next trip turns at the same entry
again, and so on (`6 -> 4 -> 2 -> 0`). In the real run that entry is part of a front, `t` is at most 4 and what follows the 0 is 1;
in the window language the turn can repeat next to a neighbour it never has in the real run. So whatever invariant
works has to say where a front can stand relative to the runs around it, which a window of up to 8 entries does not
see. The n-gram method on the raw macro steps (L and M windows separately) fails for the same reason up to n = 7.

## Fronts placed at random

`py/stack.py`'s `pass_map` makes it cheap to test placements the real run never makes. Words `c (13)^g1 s1 (13)^g2 s2 ...
(14)^k 13` with separators `s_i` drawn from the 15 common kinds above and random gaps, each run for 800 to 3,000
passes:

| separators | gaps (copies of `13`) | words | halted |
|---|---|---|---|
| all 15 | 2 to 8 | 300 | 0 |
| all 15 | 1 to 3 | 200 | 0 |
| all 15 | 0 to 3 | 300 | 3 |
| `14 31 11 1 3 4` plus any one other, except `0` | 0 to 3 | 150 each | 0 |
| `14 31 11 1 3 4 0` | 0 to 3 | 150 | 5 |

Every halt started from a `0` separator with another separator right next to it and no `13` between (`3 0 0 1`
three times in the samples printed, `4 0 1114` once), which the real run never has. So the fronts look safe wherever
they stand, as long as a `0` front has a run on both sides. A proof could be a token grammar: runs of `13`, the plain
separator `14`, and a finite set of front words, with the rule that a `0` front never touches another front. A first
automatic attempt (add every new front word a pass produces, then check the grammar again exactly) did not close in
40 rounds: it admits a single `1` or `3` between runs of length 1, which grows into families such as `1^n` and
`(32)^n` that the real run never makes. The grammar needs a minimum run length between fronts (the real run has at
least 2 almost everywhere) and the meeting words, written out by hand.

## The fronts are the digits of a counter (16 December 2026)

A trip stops at the first front that blocks B, and only the fronts up to that one change. Counting over 11,300
trips after the start-up (every 7th of 80,212, `/mnt/project-files/notes/f09-decode-item36/stack/` scripts):

- B turns at a front in phase `3 1` or `3` (about 6,900 times), or at one of the rarer words `2`, `4`, `0`,
  `3 1 1 4` (a few hundred). It **never** turns at `1 1` or `1`.
- B crosses fronts in phase `1 1` or `1` (about 6,900 times, plus `1 1 1 4`, `1 4 1 1` a few dozen), and the plain
  separators `1 4` (92,000). It never crosses `3 1` or `3`.
- A front that blocks becomes passable (`3 1 -> 1 1`, `3 -> 1`), and a front that is crossed becomes blocking
  (`1 1 -> 3`, `1 -> 3 1`).

**Correction (21 December 2026): base 4, not binary.** An earlier version of this section read blocking as 0 and
passable as 1 and called the fronts the bits of a binary counter, with front k reached on one trip in 2^k. That is
wrong. Each front steps through the four phases `3 1 -> 1 1 -> 3 -> 1` once per arrival. B crosses `1` but turns
right after it, so a trip goes on to the next front only when it meets phase `1 1`, one arrival in four. The fronts
are base-4 digits. The counter-model thread measured this on the real run (trips 20,000 to 40,000): front 1 changes
on every trip, front 2 on 0.250 of them, front 3 on 0.054 (`decode/FRONTS-PUSHDOWN.md`). That thread also finds
that the count of `13` between two neighbouring fronts never grows: it drops by 1 for every four passes of the
left front. This is observed, not proved.

**The left end.** The head's run shrinks by one `13` every two trips: a plain separator `1 4` walks to the head
(`4 (13)^3 14`, `1 (13)^3 14`, `4 (13)^2 14`, ...). When it arrives the start value is 5 for one trip, then 2,
then a new front is born next to the head (`1 3 1 3 ...`, `4 1 13 ...`, `1 1 3 3 1 1 3 ...`), a new lowest digit.
Births are rare (twice in the last 20,000 trips of the 10^9 run); the last section lists them.

**Grammar attempt.** A grammar built from this census (14 heads, 82 separators between runs of at least two `13`,
41 tail words, start value 2 or 5 only with at least three `13` first) does not close: the exact check fails on
short words where the start value and the fronts near the head do not match as they do in the real run. Any closed
language has to carry the counter: which fronts are blocking, and that the start value (1 or 4) matches the phase of
the first front. Windows and gap rules cannot see that; a grammar that keeps each front's phase might.

**Bit for the first front (second attempt).** In the real run the start value fixes the first front: start 1 goes
with a blocking first front (`3`, `3 1`; 7,911 of about 7,920 samples) and start 4 with a passable one (`1`, `1 1`;
7,909 of about 7,916; the rest start with the rare words `0`, `2`, `4`); start 5 with a passable one. Adding that rule, and adding every new separator the exact check
produces, still does not close: after 40 rounds the grammar has 291 separators and 522 tail words and keeps growing
by whole families, `(1114 13)^n` between runs and `(132)^n` in the tail. Each comes from placing census words next
to each other in ways the real run never does; the abstraction then feeds them back as new fronts. So a token grammar
with a bounded alphabet of front words does not seem to be enough: the real constraint is how far apart the fronts
are, which grows with their level. The next attempt should carry counts: a front
list with distances, and a proof that the k-th front never comes closer than a few runs to the (k+1)-th.


## Fronts with their distances (21 December 2026)

Scripts in `decode/fronts/`.

**Census** (`fgap.c`, 3·10^10 macro steps, 513,115 trips, every 7th trip after the first 2,000). There are never
more than 7 fronts. Counting copies of `13` between front k and front k+1 (k = 0 nearest the head, right-end tail
left out), the smallest gaps are 1, 0, 1, 2, 2, 5 for k = 0 to 5. So the deeper fronts stay apart, and meetings
happen only among the first three, the fast digits of the base-4 counter. In the run to 3·10^9 steps (`fmerge.c` in the
project notes) each meeting is the first front in phase `1` one `13` behind the next. The two become one front
(`1 [1] 3 -> 3`), or a word such as `3111` that later becomes `3 3` and disappears (the carry), and the gaps add.

**Meeting table** (`meeting_table.py`, output `meeting_table.txt`). Two fronts `f1 (13)^g f2` for all 16 pairs of
phases `31 11 3 1` and g = 0 to 4, between runs of 7 and 40, with the start value that goes with `f1` (1 if it
blocks, 4 if not). In all 80 cases one front or none is left after at most 18 trips, and none halts. Over a wider
grid, 5,376 cases (g up to 5, both start values, runs of 1 to 15, 1,500 trips each), there are also no halts.

**Random words with 1 to 5 fronts** (`random_fronts.py`: the 14 common front words, gaps of 0 to 20 tokens mixing
`13` and `14`, 1,000 trips each). There were 1,500 words with no halt when every `0` front has a `13` right before
it. Without that rule, 4 of 400 halted, each with `0` right after `14` or after another front.

What this suggests for a proof: a state made of a list of (front phase, gap) pairs with bounded length, the counter
rule from the previous section for trips that meet no other front, and the meeting table for gaps under 5. The last
piece is a bound showing that a `0` front is always preceded by `13`. Another thread models a pair of fronts with
the gap as a counter (`/mnt/project-files/notes/f09-fronts-onecounter/`).

## The right end (24 December 2026)

Script `decode/right_end.py`. The tape right of the body is always the packed tail `(1 4)^k 1 3`, then blank. It
grows from k = 0 to 12 in the first 20,000 trips and reaches k = 1,283 at trip 60,000.

**Crossing lemma (proved).** A trip that reaches the tail at a pair boundary with pending value p crosses all of it
and leaves `(2+p) (1 4)^k 1 3`, for every k. BR pushes 5 for each pair `1 4`, then 4 for the final `1 3`, then
meets `0 0 0` (case C), which adds 1 to the last entry. FL turns each 5 into `fl_block(5) = [2, 1]`, adding the
pending value to the first entry. The first 5 gives `[2+p, 1]` and every later one gives `[4, 1]` with pending 2,
and T = `[1]` becomes `[3]`. The script checks this against the rules for k up to 40 and all prefixes of up to two
pairs (20,951 cases). In the real run p is always 2, so the entry left before the tail is a 4.

**No halt in or past the tail.** A halt needs BR to stop at `0 0 x` with x ≥ 1. The tail has no 0, and past it
everything is 0, which gives case C. So the right end takes part in a halt only if BR stops at `0 0` directly before
the tail. (Corrected later on 24
December: an earlier version also listed a lone `1` directly before the tail, on the pair grid. There BR stops on the
tail's first 4, which is case A. It changes the tail, but it is not a halt.)

Census over 60,000 trips: 1,456 trips cross the whole tail. One trip (trip 89, while k was 11) enters it off the
grid, which shortens the tail by one; this never happens again. Trips that stop just before the tail stop on a 0, 2
or 4 (about 170 each) or on a 3. A stop on a 0 there is case B (the tail starts with 1), never `0 0`.

So a proof about the body has to show that the body never ends in `0 0` on the pair grid when a trip gets there.
The window closure on the last W body entries with free arrival
does not close (W = 6 to 12, from 847 to over 100,000 states, with spurious halts from a `0` arriving before the
window). That is the body problem again, not something specific to the right end.

## The left end, and words read one way (24 December 2026)

Programs in `decode/oneway/`; `trips.cpp` and `backward.py` were checked against `py/stack.py` on random words.
Everything here is observed or computed for the ranges given; the machine is still open.

**Births.** `trips births 300000 14` prints the word at each of the 40 trips that start with c = 5, the sign of a birth.
Numbers are copies of `13`, `|` is a wall `14`, `<..>` a front:

    107704  8183<11> 1| 2041<3> 47| 251| 253| 254| 254| ...
    140457  8555| 2021| 2034| 2040| 1719<11> 25| 254| 254| ...
    174682  4043| 4069| 4082| 3544| 1019| 347<11> 336| 510| ...
    190859  8087<11> 25| 4082| 3544| 1019| 1021| 1022| 446| ...
    223420  16201| 77<1> 3505| 1019| 1021| 1022| 446| 510| ...
    288229  14179| 4081| 4088| 4091| 1789| 2046| 2046| 72<11> 77<3> 453| ...

The time to the next birth is set by the first run alone. If the first run has r copies and ends at a wall, the next
birth comes exactly 4r + 5 trips later, in every such case from trip 23 on (r from 2 to 16,201). If a front stands
there instead, it is 4r + 21 trips in most cases (4r + 13 once, 4r + 213 once). "From birth to birth" below gives the exact rule for both cases. So births get rarer in proportion to the
run lengths. No birth in this run led to a halt; that a birth can never do so is not proved.

**What lies right of a cut depends only on what crosses the cut.** `pass_map` reads the word from left to right with
finitely many states and never looks back. So the part of the word right of any cut changes only in the trips that reach it, and
only through the state in which they arrive. That is a property of the map, not an observation. For cuts after a single
entry almost all arrivals are the same (a `1` just read, pending value 2). The others come at irregular distances: in
20,000 random words there are about 20 other kinds, with every spacing seen for the common ones, so no simple rule for them was found.

**A start set (corrected 25 December 2026: false).** No word `c M` with c = 1 to 5 and entries only 1, 3, 4 halts for all 35,872,265 words of
up to 14 entries (`trips words 134 14 120`, 120 trips each). We asked whether this holds for every length. **It does not.** For example
`5 4134314434444414` halts in trip 295 and `2 411131143144344441141333113` in trip 290, whatever stands to their right. `5 3141444341434343114444141`
halts in trip 404, and the raw machine started on that tape halts after 185,735 steps. Such words are rare (about one in 200,000 to 1,700,000 random
words of 10 to 40 entries). This says nothing against the machine itself: its own run is not known to pass through such a word. The set where each 4 stands directly after a 1
(FRONTS-PUSHDOWN.md) contains none of these words, but "What a halt needs" below shows words of that set reaching the first stage of a halt.

**Looking for a closed set around it.** None found:

- `forward -1`: the exact set after r trips, as an automaton. No halt in the first 23 trips, for words of any length. The number of states
  grows by about 1.3 per trip (25,722 after 23).
- `forward K`: the same with states merged when they accept the same continuations of up to K entries, started from
  this set or from the single word of the blank-tape run. K = 1 (both starts) and K = 2 (this set) reach a possible
  halt, which may come from the merging. K = 2 to 7 (one word) and 3 to 8 (this set) exceed 1.5 million states when made
  deterministic, after 10 to 94 rounds. K = 8 from the single word was still growing after 105 rounds (two minutes).
- `backward.py`: the words that halt within t trips. With entries up to 4 the automaton has only 11, 27, 48, 76, 110, ..., 786
  states for t = 1 to 14, much slower growth than forward. It never settles, and merging its states reached a start
  word or became too large in every setting tried (that merging script is not included).

The slow backward growth looked like the best lead, but no pattern that covers every t was found. The other F09 thread
measured that arbitrary words can halt late (trip 151 at 30 entries), and that in about 1% of 600 random tests halting depended on
two gaps jointly. So the limit over all words is probably not a regular set. The search below keeps to words like those of the real run.

**Local patterns of the real run.** In 60,000 trips the word uses entries 0 to 7 and only 26 pairs, 61 triples, 125 fours and
228 fives of neighbouring entries (with the two ends marked), none new after trip 15,841. Stepping back from "outside
these patterns, or halts" does not settle either (triples: 10,558 states after 28 steps), but it never
reaches one of the first 3,000 words of the real run.

**Learning a closed set.** A closed set here is an automaton that accepts `2 1 3`, accepts the next word after every word it accepts, and
accepts no word that halts. Finding one would prove the machine never halts.

- An exact solver search (SAT, entries up to 9) shows that no automaton with at most 5 states does this.
- Merely separating the reachable words from the halting ones is easy: 4 to 7 states are enough for the samples used (reachable words
  up to 9 entries, halting words up to 8).
- A state-merging learner, corrected with the shortest failures each round and kept to the patterns above, had 87 to 104 states after
  about 15 to 19 minutes in four runs. The shortest failure had 8 to 13 entries at that point (7 or 8 at the start). None closed. The
  size kept growing slowly, so this does not show whether such a set exists.
- Control: started from three words that halt, the learner reports a contradiction each time.

The scripts are in the project notes (`/mnt/project-files/notes/f09-oneway/`).

**A faster learner, two long runs (24 and 25 December 2026).** `oneway/learn.cpp` does the same search several times faster, with four settings side by
side (patterns of 3, 4 and 5 entries, `oneway/grams.txt`, written by `patterns.cpp`). Every failure it uses is checked again by a
direct trip, start words that halt are refused, and `verify_found.py` is a separate check for any closed set. None was found:

- Only `2 1 3` required (100 minutes): one setting stayed at 58 to 84 states for half an hour, with as few as 5 failures in a
  round. That was misleading. The two guesses checked reject the real run at trips 35 and 36: they were nearly closed only because they left the real words out.
- The first 300 words of the real run and every 60th up to trip 2,400 required (56 minutes, three settings starting from the facts of the
  first run): every reading showed the full 400 failures per round, and the automata reached 151 to 530 states, still growing. Stopped there,
  since each round had come to take up to two minutes.

So a closed automaton, if there is one, is probably larger than a few hundred states or needs another way of reading the word. This is evidence, not a
proof that none exists. A set described with run lengths as numbers, instead of a finite automaton, looks like the more natural next attempt.

## What a halt needs

Let a trip carry p (the pending value) and x (the run entry just built), as in `pass_map`. Start from any word with entries 1, 3, 4 only, so with
no `0`. Going back from the halt:

1. The halt reads `0 0` followed by an entry of at least 1.
2. A `0` is only made by a trip that stops on a `2`. It leaves `1 + p` just before the new `0`, or `4 + p` if x = 1. Any trip that gets past a `0`
   removes it. So until then only stops on the entry before the `0` change that entry, by 2 each time. For `0 0` the entry must start even.
3. p is 2 after a run entry x of at least 2, so then the entry is 3, which is odd and stays odd. So x = 1 and p is even. For p at least 2, x = 1 means that the trip has just
   crossed `1 0`, and the next entry is the `2` it stops on. So the word held **`0 2`**. (p = 0 happens only for c = 1, and then the even entry becomes
   the new c, on which no trip can stop.)
4. What stands right of a `0` cannot change while the `0` is there. So `0 2` was made by a stop on the first 2 of **`2 2`**.

So **a word without `2 2` at any time never halts**. With p = 2 the last stages are `0 2`, then `6 0`, `4 0`, `2 0`, `0 0` in five trips in a row, and the
halt in the next. All three words above do exactly this. `oneway/stages.cpp` stops with an error if a stage appears without the one before it; it never did, in the runs below.

**Lean.** `lean/HaltNeeds22.lean` proves this from the transition table (`blank_not_halts_of_no22`; kernel only): if no word of the blank-tape run holds `2 2` after its
first entry, the machine never halts from blank tape. The proof needs only one condition on neighbours: an entry before a `0` is odd, and no `0` stands before a
`2`. Without `2 2`, every trip keeps that condition and does not halt (`trip_ok`). The file also proves that one trip of the machine is the word map (`trip_run`), so it
no longer rests on the external stack reduction.

| Words | Checked | `2 2` seen | Halts |
|---|---|---|---|
| Entries 1, 3, 4 (10 to 34 entries) | 214,155 random words, 97.7 million trips | 7,152 times | 1 |
| The same, each 4 directly after a 1 | 1,491,916 random words, 213.4 million trips | 18 times | 0 |
| Pairs `1 3` and `1 4` only | 52,144 random words of 6 to 30 pairs, 36.5 million trips | never | 0 |
| Pairs `1 3` and `1 4` only | all 655,350 words of 1 to 16 pairs, 153.2 million trips | never | 0 |
| The blank-tape run | 320,767 trips | never | 0 |

Every word in the first four rows is followed until it halts or is used up; all of them were used up or halted. The blank-tape run starts with a pair word (`2`, `1 3`), so
`2 2` never appearing from a pair word would have been enough. **It does appear** (next paragraph), only not in words as short as those checked here. In the blank-tape
run even two even neighbours of any kind appear only twice, the last time in trip 91.

**Longer pair words do reach `2 2` (25 December 2026).** `3 1313131413131313141313141413141414131313131413141413` (26 pairs) has its first `2 2` in trip 569, checked with
`oneway/stages.cpp` and with both maps of `py/stack.py`; the shortest one found has 25 pairs. How it was found:

- Call an arrival irregular if it is not the usual one (a `1` just read, pending value 2). In 6,415 words with each 4 directly after a 1 that get to a stop on `6 2`, every one has a trip that has just
  crossed `1 0`, with another irregular arrival at the same place **on the very next trip**.
- Random pair words up to 16 pairs never showed that. Of 108,530 words with up to 40 pairs (800 trips each), two did, with 25 and 28 pairs. Continuing these two by every choice of
  up to 9 more pairs gives 2,046 words, and 2,044 of them reach `2 2`.
- An earlier targeted search (1.66 million tries, up to 32 pairs) had missed them. It started from random words, and the coincidence needs about 25 pairs.

So the avoidance was rarity, not a rule. None of the pair words found goes further than `0 2`, and no pair word is known to halt (a word with fronts does: "A train of fronts that halts"). In the family with each 4 directly after a 1, the first stage of a halt
(`6 0`) is reached, for example by `2 3131141111414141141413` in trip 215. No halt was found there either, in 715,000 tries around that word, but nothing
now suggests that either family is safe. The Lean theorem is about the blank-tape run itself and is not affected.

**What this means for a proof.** A set of words chosen only by which entries may stand next to each other is probably too large. A proof has to use how the
blank-tape run spaces its fronts. Trips that cross `1 0`, the start of every route to `2 2` seen, happen only 4 times in its first 432,896 trips, the last in trip
24,037, while its runs keep growing. That suggests such coincidences get rarer with time, but does not exclude them. The search scripts are not included.

**Reading it by letters.** Each entry can also be read as a small machine that takes in the arrivals from its left and passes some on. Over
45,000 random words only 23 kinds of arrival occurred, but what a single entry turns into has no bound (over 2,000 entries seen). A rule on
neighbouring arrivals and the gap between them is not preserved: mixtures of allowed neighbours give new ones at a steady rate, for every window
size tried, and for the loosest rules those lead to a halt. The scripts for this are not included.

## From birth to birth

**A faster simulator (25 December 2026).** `oneway/jump.cpp` runs the same trip map on run lists and jumps over whole stretches of trips. Since a trip reads the word
once from left to right, it sends many equal arrivals into a part of the word at once: it finds a cycle after which the part has the same shape with run lengths changed by
constants, checks the cycle a second time, and repeats it as often as the shrinking runs allow. It gives the same word as `py/stack.py` on 8,303 random start words
(399 of them halting, up to 1,500 trips) and as a plain simulation of the blank-tape run at 191 trips up to 45,000. No jump is made over a trip that crosses `1 0` or makes `6 2` or
`2 2`, so all of these are listed. It is a trusted computation, not a proof.

**300 million trips** of the blank-tape run (`jump run 300000000`, about six minutes): no halt, no `2 2`, no `6 2`. A trip crosses `1 0` inside the word only five times, near trips 11, 9,685, 15,759,
23,892 and 6,700,025 (the program gives the start of the stretch, so these numbers can be a little low).

**The birth rules.** A birth is a trip that starts with c = 5. Write the word there as `5 [r] 14 [a1] 14 [a2] ...` (`[r]` = r copies of `1 3`, `14` = a wall). `oneway/births.py`
checks these rules on every birth:

- The next birth comes 4r + 5 trips later. If a front stands in the way, `5 [r] 11 [g] 14 ...`, it comes **4r + 8g + 13** trips later. This covers 77 of 78 births; the one exception is the
  first, in trip 4. The earlier odd cases (4r + 21, and once 4r + 213) are g = 1 and g = 25.
- In between, one front travels through the list. Start with `left = r`. For each run `a`, let e = 1 if the run **before** it (r for the first) is even, else e = 0.
  - If a + 1 + e is at most `left`, the front crosses the run and its wall. The run becomes **2a + 1 + e** and `left` drops by a + 1 + e.
  - Otherwise it stops inside. It leaves `[2 left + 1 - e] 11 [a - left - 1 + e]`, and everything further right is untouched by it.

  The old first run is used up. From trip 300 on, this is right for all 53 runs crossed and all 20 stops, to the last copy. It does not cover lists where the first front meets
  another front (34 births, next section).

**What the rules say.** The new run at each place is even exactly when the old run at that place was, so parity is carried along and never mixes with the sizes. The map only compares,
subtracts and doubles as long as only one front moves. With a second front this changes, see the next section.

**Near-ties keep coming.** Whether a trip crosses `1 0` depends on fronts and walls meeting almost at the same time. The run lengths do not spread out evenly: many are a power of two
minus a small number, fed in from the right end (at trip 249,295,648 the list starts 2^24 - 3,177,934, 2^23 - 4, 2^23 - 3). So near-ties do not
simply get rarer as the numbers grow, and "it becomes ever less likely" is not a safe argument. An exact map of the list is needed.

## A second front

The births that the rules above do not cover all have a second front in the list: a separator `3`, `1`, `31` or `11` is a front in phase 0, 1, 2 or 3, and `1114` and `1411` are a front next to a wall. Two laws describe it
(`oneway/front_laws.py`; computation, not a proof). An *arrival* is a trip that reaches the front.

**One front is an exact counter.** After n arrivals a front that started in phase p has sent on floor((n + p) / 4) trips, also while it crosses walls. With R copies of `1 3` between it and the next wall, it has
u = 2R + (2, 1, 2, 1)[p] arrivals left in its run, and each arrival adds one copy on its left and takes one from u. It then stands in phase 0 behind the wall after u + 4 arrivals if
u + p is divisible by 4, and after u + 2 otherwise. Right in 3,843 of 3,843 random cases (up to four runs of up to 3,000 copies; 157 more ended on a wall and were not compared).
Between two births the second front gets r + 2 arrivals. That is right in all 9 real births that can be compared this way, where the first front stays clear of it.

**A front that catches the next one.** Take a front in phase p, g copies behind a front in phase q. Let e = 1 if p is 2 or 3, else 0.

- If **g + q + e is divisible by 4, both fronts vanish**, and the runs around them become one run.
- Otherwise one front is left, which goes on through the right-hand run.

Right in 4,000 of 4,000 random cases with g up to 20,000; both vanished in 991. Both outcomes happen in the blank-tape run: `jump meet 30000000` lists 23 meetings of plain fronts after
trip 4,000, and both fronts vanish in 7 of them.

**Remainders decide.** The gap g is itself the result of such counts. The second front moves about r/2 copies between two births and the third about r/8, always
rounded down, so the remainder of g modulo 4 depends on r modulo 8, or on r modulo 32 one front further on, and so on. Changing r by one changes the phases and gaps of the later fronts,
and later decides whether two long runs with thousands of copies join. The list of runs is a map that branches on remainders of numbers it has divided and doubled before. In that sense
the machine **is Collatz-like**. That is a judgement on the shape of the map, not a theorem.

It does not mean that the question is out of reach. A proof only needs "never `2 2`", and an invariant could ignore the remainders. But local invariants are ruled out
so far: words made only of `1 3` and `1 4` can reach `2 2` ("What a halt needs"). An invariant would have to say something about the list that holds for every remainder.

## Even pairs: where a halt can start

Everything here is computation (`oneway/evenpairs.cpp`), not proof. The searches are random unless it says "all".

**A halt starts with two neighbouring even entries.** The halt reads `0 0`, and every earlier stage of the known routes (`2 2`, `4 2`, `6 2`, `0 4`, `2 4`, `4 4`) is also a pair of
neighbouring even entries, an *even pair*. A trip over a word without an even pair does not halt. It can make one in only four ways: the trip starts with 1, it starts with 3, it crosses `1 0`, or
it crosses `1 2`. This holds for all 3,815,163 words of 2 to 9 entries from 0 to 6 that have no even pair. In the blank-tape run an even pair is made in trips 1 and 90, and never again up to
trip 400,000 (plain simulation).

**Rare between separated walls.** (Corrected: it can happen, see "The claim about separated walls is false".) If every two neighbouring walls have at least one copy of `1 3` between them, no even pair appeared in random tests: 0 in 190,000 random clusters with up to five fronts in the
middle of the word, and 0 in 170,000 at the left end, whatever the gaps and phases. With touching walls (`14 14`) pairs are common. Walls do not move and fronts only add copies between
them, so gaps between walls do not shrink. At every birth from trip 5,000 to trip 249,295,648 the smallest gap between two walls is at least 2, except in the untouched part at the right end.

**The untouched end.** Every trip that gets through to the blank adds one more `14` there, so walls touch in that part. The leading front lives in it. It crosses one wall for every four arrivals and sends one trip on, so the
untouched part keeps its length: 1,875 or 1,877 walls at every birth since trip 79,062. What fronts near it can do:

| fronts close together | words | even pair | `6 2` | `2 2` |
|---|---|---|---|---|
| one or two, all small cases | 30,148 | not counted | 0 | 0 |
| one or two, random | 600,000 | common | 0 | 0 |
| three to nine, random | 930,000 | common | about 2 in 10,000 | 0 |

A lone front with the right parity (an even number of copies up to the untouched walls, seen from the last wall) makes no even pair at all. With the wrong parity it makes one, leaves the odd run behind and is right again.

**At the untouched end a halt needs at least three fronts close together**, as far as these searches go. (The middle of the word is not excluded, see the correction above.) In the blank-tape run that has not come close since the first 10,000 trips or so. At trip 249,295,648 the next
fronts behind the leading one are 5,218, 60,751 and 186,937 copies away from the untouched part. The remainders of the last section decide which fronts survive on the way, but not whether a single
meeting is safe. The words over `1 3` and `1 4` that reach `2 2` have many touching walls, so they do not contradict this.

## Separated walls: safe for 60 trips, not yet for ever

**The claim, in its simplest form.** Take any word of entries 1, 3 and 4 in which each stretch between two consecutive 4s is not empty, not `1` and not `111`. The stretches before the first 4 and after the last are
free. Let every trip arrive after a 1 (state W, `p = 2`), which is how a trip leaves two or more copies of `1 3`. The claim: then no even pair ever appears. (It is false in the long run, see "The claim about separated walls is false".) This contains fronts and separated walls in the middle of the word, for all gaps and phases.

**Proved by an exact computation: it holds for 60 trips, for words of every length.** `oneway/separated.py` computes backwards the set `S(m)` of all words that have no even pair now and after each of the next `m` trips
(entries limited to 0, 1, 2, 3, 4, 6, which only makes the set smaller). It is a finite automaton with 1,173 states for `m = 20`, 6,260 for 40 and 19,582 for 60, and it contains every word of the claim each time. The check takes 45 seconds.
In more than 2 million random words no even pair came later either.

**Not proved: all trips at once.** That needs one regular set that contains these words, has no even pair and is mapped into itself. None was found. What was tried, and how it failed:

- Windows of 3 to 10 entries, and lists of forbidden factors with automatic repair: they always let an even pair in, or the list grows without end. Whether a factor is safe depends on whether a run of `1 3` further left is even or odd, at any distance.
- Merging states of the exact forward set (1,170 states after 20 trips) as long as `S(m)` allows it, for `m` from 8 to 30: the merged set leaves `S(m)` after 3 to 11 rounds.
- Learning the set of words that are safe for ever from examples (L*): still growing at 500 to 1,400 states, also with walls at least two or three copies apart. Used as a guide for the merging, the unfinished sets fail within five rounds.

Touching walls do come up for a while: `4 1 4` appears in about 1 of 75,000 random words, through `1 0 3 4`, `3 6 1 4`, `3 4 1 4`, `3 2 1 4`, `3 0 1 4`. So "walls never touch" is not an invariant, and a proof has to allow for this.

## At one fixed place: all trips at once

**Every word of the separated form with at most 360 entries never halts, whatever the number of trips.** This is exact and exhaustive (`oneway/places.cpp`, 30 seconds). It holds for all trips but a bounded length; `separated.py` holds for all lengths but 60 trips.

**The idea.** Cut the word at one place. A trip that stops to the left of the cut does nothing to its right. So everything to the right depends only on the list of states in which trips pass the cut. At the left end every trip is a plain pass (state W, `p = 2`).
After any finite prefix the list is a few states and then plain passes for ever. One more entry turns one list into the next, and that computation ends, because the entry settles (after at most 141 trips here). Two prefixes with the same list are the same from there on, so a
breadth-first search over lists covers all words.

| words | up to | lists | result |
|---|---|---|---|
| separated walls | 360 entries | 2,219,031 | no halt |
| only entries 1 and 3 | any length | | no halt, see below |
| any entries 1, 3, 4 | 156 entries | | shortest halting word has 156 entries |

The last row shows that the method finds halts: with touching walls the first one is `1 (1 4)^55 1 1 (1 4)^13 1 1 1 4 1 4 1 3 1 4 1 1 1 3 4 4 1`, 156 entries. A brute-force program without lists agrees on all 82,198 separated words of up to 11 entries, and its lists agree on 1,500 random longer words.
Near-repeating random words with separated walls (1.4 billion entries, all trips) also gave no halt, and no even pair made from a single entry; with touching walls there is about one such pair per word.

**Entries 1 and 3 only: safe for ever, any length.** A plain pass, or a pass that has just read a 1 or a 3, reads and writes only 1s and 3s and then stops or leaves in one of the same three states. The halt needs a 0.

**What stops a proof for all lengths.** The number of lists grows about like the cube of the length, because the waits between unusual trips can be anything. A list holds at most 6 unusual trips for words of up to 360 entries. Tried without success:

- One set of allowed states per place, without memory. This cannot work: it allows the same states before and after a wall, so it would also show that touching walls are safe, which is false. (Millions of random tests did not notice this.)
- Places that remember how they were made and their last 1 to 4 kinds of passes: 54 variants reach a halt by mixing histories or do not close.
- Treating every long wait as one symbol: no halt, but still growing at 800,000 lists.
- A law that waits grow: false, a wait of any length can be followed by none.

## The claim about separated walls is false

**A word of 103 entries with separated walls makes an even pair.** It is 97 entries of 1 and 3 followed by `4 3 4 3 3 3`. After trip 145 it contains `4 4`, at entry 289. A second word (104 entries, walls `4 1 1 4 1 1 1 1 1 1 1`) makes `6 4` after trip 139.
`oneway/even_pair_word.py` checks both by plain simulation, and an older separate simulator agrees. So the first version of the claim ("then no even pair ever appears") holds for 60 trips but not for ever. The millions of random words missed this.

**Why.** Words over 1 and 3 choose what arrives at the wall behind them. They only ever send three kinds of passing trips: a plain pass `w`, a pass with a pending 1 (`a`) and one with a pending 3 (`b`). In what order they come is up to the word. All `3^n` orders of the first `n` trips do occur
for `n` up to 6, and the longest word needed has 1, 5, 13, 37, 125 and 469 entries: about four times more for each trip. The order `a a w^3 a w^6 a w^30` pushes the walls of `4 3 4 3 3 3` together.

**No distance protects a wall against every order.** A wall with 5 or 6 entries behind it sends on only `w`, `a`, `b` as long as its contents have at most 24 entries (all orders checked), but with about 29 entries in front of the wall it breaks. With 7 or 8 entries it holds up to 30 entries of contents, where the check stops.
In a search that forgets the entries in front of the wall, walls 5 and 8 apart are also pushed together.

**A halt behind separated walls: open.** None was found, and none exists up to 360 entries. An even pair costs at least 4 unusual trips here, and going on from `4 4` costs at least about 5 more (searches with a few entries kept in front of the wall). At a factor of four each, that means words of very roughly 100,000 entries.
The words of the blank-tape run are longer than that, so the middle of the word cannot be ruled out as a place where a halt starts.

## A train of fronts that halts

**This word halts:** `5[17000] 1[3938] 3[984] 11[245] 3[61] 1[15] 1[6] 14 14 [4] 14` (`[n]` = n copies of `1 3`; six fronts, then two touching walls). It is made only of the pieces of the blank-tape run. The machine itself, step by step on
this finite tape of 133,564 cells, halts after 18,315,244,834 steps (`oneway/halting_tape.c`, about a minute). `oneway/jump.cpp` agrees (`jump lists`, trip about 33,985).

**What it disproves.** All its entries are 1 and 3, and 4 directly after a 1. So "no word of L0 halts" (FRONTS-PUSHDOWN.md, "Every packing of fronts and walls") is false, and with it the hope that spacing and timing do not matter.
No proof can rest on the form of the word alone: it has to say something about the distances between fronts in the blank-tape run.

**How it was found: distances in ratio 4.** A front passes on one trip in four. So fronts at distances like 3938, 984, 245, 61, 15 all reach the walls at the same moment, and there they can do together what single fronts cannot.

| fronts before touching walls | distances | words | `2 2` | halts |
|---|---|---|---|---|
| up to 6 | random, up to 60 | about 5 million | 0 | 0 |
| 3 | ratio 4 | 2.7 million | 0 | 0 |
| 4 | ratio 4 | about 800,000 | about 1 in 600 | 0 |
| 6 | ratio 4, grown front by front (`oneway/trains.cpp`) | 346 | common | 1 |

Fronts with at least one whole copy between them can also send every order of the first n trips to a wall, checked for n up to 5; the longest word needed has 3, 14, 50, 186 and 722 entries, about four times more per trip.

**The halt is tuned to the copy.** Changing any one of the six distances by 1 to 12 removes it (138 changes tried). Without the wall that touches the first one there is no halt either. In the cases tried it does not matter what stands further right, as long as there is another wall or a long run, and more touching walls, as at the untouched end, also work.

**The blank-tape run is not near such a train.** At its births from trip 2,000 to 249,295,648 there are 248 pairs of neighbouring distances between fronts. In 15 of them the ratio is between 3.2 and 5, and never twice in a row. The halting word has five such ratios in a row, each exact to a copy.
So a halt looks very unlikely, and less likely as the distances grow, but this is an estimate and not a proof.

## How far the third front is when two meet (28 December 2026)

With the program of `lean/Fronts.lean` the run can be followed to any size, so the distances asked for above can be measured. `lean/Meetings.lean` (`lean/check_long.sh meetings 340`, about
7 minutes, a computation and not a proof) records every place where two fronts stand so close together that the program treats them as one piece, and how many symbols X and W lie between them and the next front on the right.

| trips | two fronts joined | with a third front | the nearest third front |
|---|---|---|---|
| 2^10 to 2^20 | 21 | 18 | 2^2 |
| 2^20 to 2^30 | 43 | 39 | 2^10 |
| 2^50 to 2^60 | 38 | 35 | 2^35 |
| 2^100 to 2^110 | 35 | 33 | 2^91 |
| 2^150 to 2^160 | 41 | 39 | 2^139 |
| 2^200 to 2^210 | 30 | 28 | 2^190 |
| 2^250 to 2^260 | 29 | 27 | 2^242 |
| 2^300 to 2^310 | 37 | 34 | 2^293 |
| 2^330 to 2^340 | 36 | 32 | 2^322 |

- There are three to five such meetings for each doubling of the number of trips, over the whole range (a step that is tried again is counted again).
- From trip 2^20 to 2^340 there are 1036 meetings with a third front. In each block of the table the nearest third front is at a distance of at least 2^-15 times the first trip number of the block. So the distances grow like the number of trips itself.
- Not covered: how far the next front on the left is, and tapes that the program never joins.

**What this says about halting.** The halting tape found above needs six fronts that arrive together, each distance exact to a copy. In the run there are never even three fronts close together, and when two
meet the third is about as many symbols away as there were trips. If such a distance is as good as random, the chance that a third front arrives at the exact moment is a constant divided by the number of trips, and
there are a few meetings per doubling. Lean excludes the first 10^100 steps; beyond them the sum is of the size of 10^-90. **So this machine almost certainly never halts.** This is an estimate, not a proof. Its weak point: some distances
are not random at all. At a trip near 2^73 two neighbouring distances were 2^67 - 15 and 2^65 - 9, which is a ratio of 4 to one part in 10^18. What is needed is a law that such exact ratios never come several in a row.

## Next steps

Parked on 25 December 2026; the README says what would be needed to pick it up again.

The remainders decide what arrives at a wall, and with the right order of arrivals even separated walls meet. So they do matter after all, and a proof that ignores them cannot work. What is left:

- Find a law for the distances between the fronts of the blank-tape run, for example that three neighbouring distances are never close to ratio 4 twice in a row. Without such a law there is no proof, because words with tuned distances do halt.
- Look for a law that limits which orders of trips the blank-tape run itself sends. Words in general can send any order.
- Go through all meetings of two fronts at the untouched end as a finite table, for a proof instead of a search.
- Prove a bound on how close the third front can be when two meet. Measured on 28 December to 2^340 trips: about as far as there were trips (section above). This is the hard part, since remainders decide which fronts survive.

The older steps:

1. Lean: port the eleven rules (or cite the DeepMind file) and prove facts 1 and 2 on the list model; both are short
   inductions.
2. State the front cycle as a lemma on `pass_map`: `X^m s X^n -> X^(m+1) s' X^(n-1)` for each phase `s`, for all
   `m, n` (a finite check on the transducer once `X^m` is read as a loop).
3. Give the grammar one base-4 digit (the phase) per front and tie the start value to the first front, then
   check it exactly. Write the token grammar by hand (minimum gap 2, the meeting words from the separator census) and check it with
   the exact product check of `decode/window_closure.py`, adapted from windows to the grammar's automaton.
4. Enumerate front meetings as words `s X^j s'` with small `j` and run `pass_map` on them until the fronts separate
   again or a word repeats; the meeting table is the case analysis the proof needs, and the only place left where
   `0, 0, nonzero` could form.
