# 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---

bbchallenge id 69718, group G08. Whether it halts from blank tape is **open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 1LC | 0RA |
| C | 1RD | 0RC |
| D | 1LA | 0LD |
| E | 1LB | 0LF |
| F | 1LC | --- |

## What it does

A two-sided bouncer. At the left end the tape is a mix of runs of the word `001011` and short blocks like
`000 10 11 0 11 0 11`; at the right end it is stretches of `1010…` separated by `00`. C erases blocks of 1s going
right and D erases them going left; the left end carries a zone that
is crossed but never changed (below), and between the two lies an irregular part.

The machine halts only when F reads a 1; F is entered from E reading a 1, so `1 E> 1` halts, and `1 1 A> 1`,
`1 1 1 D> 0`, `1 1 C> 0 0` lead there.

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10⁴ steps (kernel) and 10⁷ (`native_decide`).
- `lean/Rules.lean` (kernel, written by `py/rules.py`): `erase_C`, `erase_D` and the halting situations.
- `lean/Zone.lean` (kernel, hand-written): the settled zone at the left end, below.
- `lean/Opening.lean` (kernel, hand-written): how the stored text is opened, and the walls.
- `lean/Walls.lean` (kernel, hand-written): how new letters and new walls are made.
- `lean/Gates.lean` (kernel, hand-written): how gates are made, and the cycle of walls and gates.
- `lean/Fork.lean` (kernel, hand-written): a halt needs an unsafe fork.
- `lean/Both.lean` (kernel, hand-written): both sides stay clean, and the five dangerous words.
- `lean/Source.lean` (kernel, hand-written): the four sources of a dangerous fork.
- `lean/Gaps.lean` (kernel, hand-written): the stored side as a list of gaps, and the one stored word a halt needs.
- `lean/Period.lean` (kernel, hand-written): dangerous stored words come in families with period 3.
- `lean/Flip.lean` (kernel, hand-written): every move flips the cell it reads.
- `lean/Copy.lean` (kernel, written by `py/fronts.py`): fronts copy text into the settled zone.
- `lean/Meet.lean` (kernel, hand-written): fronts keep their distance; a front and a single `101` make two letters `v`.
- `lean/Signal.lean` (kernel, written by `tools/signal/gen_signal.py`): the crossings next to the start cell are periodic.
- `c/grow.cpp`: grows the set of allowed pieces of K cells and looks for a halting tape in it.
- `c/after.cpp`: what is written behind `10000`, on the real tape and on changed tapes.
- `c/visits.c` (trusted, our code): in the first 2·10⁸ steps the machine is in state F 111,044 times, always on a 0.

## The settled zone at the left end (25 December 2026)

Read from the left end inward, the tape at a visit is the header `11100100`, then a word in two letters, `u = 101100` and
`v = 0101101`, then the rest. The word is the settled zone. Proved in `lean/Zone.lean` (kernel), for every word `w`:

- `leave`, `outward`: the head crosses the header and all of `w` to the end of the tape, turns, and crosses it again, in
  `102 (|w| + 1)` steps in all. It never halts there.
- `zone_visit`: the visit puts back the same header and the same word, 3 cells further out. So the word is carried along
  and never changed by being crossed.
- `zone_visits`, `zone_never_halts`, `zone_halts`: if every trip from the zone's inner edge into the rest comes back
  without looking past the last 11 cells of the crossed zone (`Ret`), the word plays no part in whether the machine halts.

That is why the depths repeat every two visits: a visit moves everything out by 3 cells, `u` has 6 cells, so if the inner
edge is to stay at the same cell the zone must take in one `u` every two visits. The zone grows because the head keeps
leaving new letters at its inner edge, not because the zone itself changes.

Measured (`c/zone.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 0, 10^8 steps): the end moved by 3 cells at 2,161 of 2,194
visits, the inner edge was back at the same cell after two visits 1,344 of 2,193 times, and `Ret` held at 2,186 of 2,195
visits when the last two letters at most are counted to the rest. At the other 9 (steps 2,466, 47,725, 63,534, 194,254, 1,525,344, 4,299,916, 70,650,641, 70,858,257 and 70,912,248) the head goes deeper
into the zone. The large ones start a new epoch: the old zone becomes the text that is being rewritten and a new
zone starts from nothing. Epochs begin near steps 4.3·10^6, 7.07·10^7 and about 2.5·10^9. At 1.8·10^10 steps the zone had 7,869 letters.

**Can it halt inside the zone?** No, by the theorem. A halt can only come from the rest, or from a trip that opens the
zone. 202 tapes with random letters in the zone, each run for 3·10^7 steps through an opening, gave no halt. Searches for
a closed tape language (automata learnt from which tapes halt, and windows of up to 24 cells) did not close, so whether
the machine halts is still open.

## How the stored text is opened (25 December 2026)

On its way out to the left end the head carries the header `1110010` through a crossed text. What happens depends on the
distance from the header to the next `00`, counted mod 6 (`lean/Opening.lean`, kernel, for every text):

| cells before the next `00`, mod 6 | what happens | theorem |
|---|---|---|
| 0 | the text is put back, 3 cells further out | `outward` (`Zone.lean`) |
| 4 | the text is opened: every letter stays in its place and gets a new spelling, `u = 001011`, `v = 0001001` | `opening` |
| 2 | the head meets a wall and is sent back; the text it passed moves out 3 cells and the wall is used up | `wall_visit` |

In Lean the opened letters are cut one place over (`010110`, `0010010`). A wall is `010010`, read outward, and becomes
`101`; a second kind, `0010010`, becomes `0101` (`wall_visit₂`). Both take 148 steps, plus 102 for every letter passed.

Measured. At the visit of step 70,650,641 the text is opened: 511 of the 580 letters, 155 of them `v`, are then on the tape in the new
spelling at the same cells, and the outer letters are already being rewritten. From there the head eats the opened text
from its outer end. In 10^8 steps the head turned back 15,601 of 22,447 times (70%) at the end of the tape or at one of the two
walls (2,214, 10,487 and 2,900; `c/walls.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 0, trips of more than 30 cells).

Not known: the other turning points, and what new text an opened text gives (partly answered below: a front copies text into the zone). No simple rule
from old letters to new ones was seen: the part between the new zone and the opened text spreads until it covers all of it,
and trips of very different lengths cross it.

## How new walls are made (25 December 2026)

Proved in `lean/Walls.lean` (kernel, for every text; words are read from the left end inward):

| step | rule | theorem |
|---|---|---|
| 1 | on its way in the head meets the gate `0101100`, leaves `0101101` and an extra `101` there, and goes back out: the stored text has gained a letter `v` | `birth`, `text_grows` |
| 2 | on the next way in, the extra `101` in front of a letter is written as a wall: `010010` before `u`, `0010010` before `v` | `extra_wall` |
| 1 and 2 | a gate with a letter behind it gives a new letter on this visit and a new wall on the next way in | `wall_made` |

So each `v` made at a gate brings an extra `101`, and that is what turns into a wall.

Measured in 10^8 steps (`c/births.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 0): the gate was used 48,145 times, 33,220 of them with a
letter behind it, and 33,220 of those gave a wall on the next way in. In all, 48,483 walls were written from an extra `101`,
and the head met a wall 47,515 times (the two counts are close, but single walls were not traced).

## How gates are made, and the cycle (25 December 2026)

Proved in `lean/Gates.lean` (kernel). A wall that has sent the head back is a `101`. When the head next passes it on its
way out, it leaves a gate `0101100` there, whatever lies beyond (`used_wall_leaves_gate`; two used walls and a `u` leave
two gates, `two_gates`). So the pieces form a loop:

    wall -> used wall 101 -> gate 0101100 -> letter v and an extra 101 -> wall

`cycle` proves one whole round in a case where nothing else comes between: a used wall, any number of letters `u` (at
least one) and a `v`. After 274 + 120 j steps (j + 1 letters `u`) the head is back at the wall it has just used.

Extra `101`s come from three moves: the gate (`birth`), a gate met just after another `101` (`gate_behind_101`), and a
letter `u` passed while a `1` follows the header (`extra_from_header`).

Measured in 10^8 steps (`c/gates.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 0; a piece counts for the rule that wrote its
last cell): 47,527 of 48,145 gates used (98.7%) were left by a used wall. 48,159 of 48,483 extra `101`s written as walls (99.3%) come
from the three moves (33,220, 13,597 and 1,342).

Not known: an order in which these moves follow each other, which is what a proof about halting would need. The loop is
about single pieces; how many are on the tape at once, and where, is not described.

## A halt needs an unsafe fork (25 December 2026)

Proved in `lean/Fork.lean` (kernel). Call the tape left of the head the stored side. A **fork** is a visit in state C with
`110` just left of the head and `1110` starting at the head's cell. Read the cells beyond the `1110` going right. The fork is **safe** if they
begin with `0`, `1100` or `10100`.

- If every fork of the run from blank tape is safe, the machine never halts (`never_halts_of_safe`). So a halt needs an
  unsafe fork first (`halt_needs_fork`).
- The same holds from any tape whose stored side has no `111` and no `1100` (read towards the head), with the head in one
  of 60 local positions, and with anything at all on the other side (`never_halts_of_inv`).

The reason: a halt needs `111` on the stored side. That can only form from a `1100` there, the machine makes such a `1100`
in passing and removes it within a few moves, and only an unsafe fork can turn it into `111`. The proof follows the machine from
each of the 60 positions until it is in one of them again (at most 36 steps); neither side of the tape is bounded.

Measured in 10^9 steps (`c/forks.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 0): 2,637,269 forks, all safe (2,531,399 with
`1100`, 102,958 with `10100`, 2,912 with `0`).

Not known: why every fork is safe. An unsafe fork does not have to lead to a halt, so finding one would not decide the
machine either. But a proof that the right side never offers another word at a fork would prove that the machine never halts.

## The words offered at a fork (25 December 2026)

Proved in `lean/Both.lean` (kernel), sharpening the theorem above. The unread side stays clean as well: read from the head
outward it never has `111` or `0011` (apart from the `111` of a mark `1110`). With both sides clean, only five beginnings
of the word after the `1110` are **dangerous**:

    10001   100101   10101   101101   1101

- A halt needs a fork with a dangerous word (`halt_needs_danger`); a run without one never halts
  (`never_halts_of_no_danger`).
- The danger is real: at a fork with the word `100010100` the machine halts after 99 steps, and with `110101100` after 83,
  whatever else is on the tape (`danger_can_halt`).

Measured in 10^9 steps (`c/words.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 0): of 2,637,269 forks none is dangerous. The
words begin with `0`, `1100` or `10100` only. Looking at 24 cells there are 684 different words, and the number keeps
growing with the length, so they are not a short list. 99.87% of the forks are reached by one short move: the head stands
on `0110` with `100` before it and turns that into `1110` with `110` before it, and leaves the word as it was.

Not known: why no dangerous word turns up. Such words do follow a `1110` at other marks (`10001`, `100101`, `10101` and
`1101` in the first 2 * 10^7 steps from start state 0), only never when `110` stands before the head. So the missing fact links
the two sides of the tape: what is stored just before the head and what comes after the `1110`. Rules about short words alone do not explain it: a search that keeps track of
which words of up to 14 cells occur on each side, but not of where, still reaches a halt.

## Where a dangerous fork can come from (25 December 2026)

Proved in `lean/Source.lean` (kernel). Following a dangerous fork back, almost every way into a fork turns out to be harmless:
the head has written the start of the word itself just before, and what it writes there is never dangerous. Four **sources**
remain. In each the head is on its way out into the stored side, and a short word is stored right before it (read towards
the head; cells from the head's cell on are read away from the stored side):

| state | stored just before the head | from the head's cell on |
|---|---|---|
| C | `11010010` or `10000010` | `01101` |
| D | `11010010` or `10000010` | `10010` |

- A halt needs a source (`halt_needs_source`); a run without one never halts (`never_halts_of_no_source`).
- A source can lead to a halt: with `110100101` stored and `0110100` from the head's cell on, in state C, the machine is at
  a source after 3 steps and halts after 107, whatever else is on the tape (`source_can_halt`).

This is what ties the `110` before a fork to the word after it: the head carries the word from the stored side to the
other side while it moves out, and a dangerous word next to `110` can only come from one of these stored words.

Measured in 10^9 steps (`c/sources.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 0): no source. The head was in state C at `01101` 45,389,239 times
and in state D at `10010` 23,717,421 times, and never with one of the two stored words before it. In state C the two words are
not there with `0110` either, whatever the next cell is.

Not known: why. The question is now about the stored side alone: does the head, in these two positions, ever meet
`11010010` or `10000010`? Longer lists of short forbidden words (up to 12 cells) did not settle it.

## How the stored side is built up (25 December 2026)

Between five modes of the head there are 62 moves, listed by `py/moves.py` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`. Three matter
for the stored side:

- **P** writes: it reads the other side as pieces `01`, `101`, `1101` and stores `10`, `100`, `1000` for them, until it meets `00`.
- **k** (with the helpers D and E) takes stored words away again and writes them, respelled, to the other side.
- **K** turns the head round.

So the stored side is best read as a list of gaps: the number of `0`s after each `1`. Proved in `lean/Gaps.lean` (kernel, about
75 seconds and 4.5 GB of memory), as long as no source turns up:

- a gap is at most 3, except right at the top, where it can be 4 or 5 for a moment;
- a gap of 3 is only found among the last few cells, never deeper; no two gaps in a row are 0 below the top, and a gap 0 is not followed by a gap of 2 or more (`Built`,
  `Clean`; the exact places are in the list `marks`).

This removes two of the four sources above, because `10000010` has a gap of 5. **A halt needs the stored word `11010010`**, the
gaps 0, 1, 2, 1, right before the head (`halt_needs_word`, `never_halts_without_word`).

Measured in 10^9 steps (`c/gaps.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 0; every 16th mark, the 40 gaps nearest to the head): at
10,701,526 marks the word `11010010` is not stored anywhere at the marks k and K, neither at the top nor deeper.

Not known: why. Followed further back in the same way, the word needs other words such as `11010110110`, these need others, and
their number grows with every round (7, 6, 7, 8, 19, 39 in one search), so this chain does not end by itself. A closure over
all words of up to 18 cells on both sides also still reaches a halt.

## Period 3 (25 December 2026)

The list of stored words that lead to `11010010` has a pattern. Read a stored word as gaps (the number of `0`s after each `1`); most
gaps are 1. **Making a run of gaps of 1 longer by three changes nothing.** Proved in `lean/Period.lean` (kernel):

- On its way out the head takes `101010` away in 18 steps, writes `010110` on the other side, and is in the same situation as
  before (`pass`, `passes` for any number of them). So a long run matters to what lies below only through its length modulo 3.
- An infinite family (`family`): for every n the stored word `11010010 (101010)^(n+1) 100010` with the head at `0110` leads to
  the source after 26 + 18 n steps, whatever else is on the tape.

Measured (`py/period.py` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`): there are 504 shortest dangerous words of at most 28 cells that begin
with a `1`. In 1,996 of the 1,999 places where they have a run of gaps of 1, the lengths 4 to 16 are dangerous with period 3.

This is why lists of short forbidden words cannot settle the question: they do not see the length of a long run modulo 3.
A description that does count modulo 3 was tried as well (`c/closure.cpp`, up to 6 runs on each side). It still allows a
halt, so more is needed. The real run looks simple in these terms: with two runs kept on each side it uses about 300 classes
on one side and 250 to 270 on the other in 8 * 10^7 steps, and few new ones towards the end.

## A description learnt from the run (25 December 2026)

To prove that the machine never halts it would be enough to have a finite description of the tape: every text on each side of the head
gets one of finitely many states, and no halt is reachable from them. We tried to learn one from the run itself
(`c/complete.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`; our code, trusted). Two texts get the same state when their last M runs of equal
gaps agree, with run lengths counted modulo 3.

- With M = 2 the run uses about 300 states on one side and 250 to 270 on the other, and with only the transitions seen in the run no halt is reachable.
  But about 100 transitions that the description needs are never seen in the run, so it is not closed.
- **These transitions cannot be filled in.** Even if each of them leads to a new state of its own, which is the most careful choice, a
  halt becomes reachable. This was found for M = 8, so it holds for every smaller M too: no description that
  treats two texts alike when their last 8 runs agree can work, whatever it does elsewhere. (The transitions come from 3 * 10^8 steps.)
- **A conserved parity.** Every move flips the cell it reads (`flips`, `lean/Flip.lean`, kernel), so a cell holds a 1 exactly when the
  head has left it an odd number of times, and the parities of the 1s at even and at odd places follow the number of steps modulo 4.
  Letting the states know these parities and the length modulo 6 does not help: for M = 1, 2 and 3 a halt is still reachable.

This says nothing about whether the machine halts. It says that what keeps the run away from a halt is not visible in the last few
runs before the head, so a description has to remember something from further away, and we do not know what.

## Text is copied into the zone by a front (25 December 2026)

After an opening, a new zone grows. Where do its letters come from? At the inner edge of the zone stands a **front**, a short fixed word,
and behind it lies text in the letters `u` and `v`. Proved in `lean/Copy.lean` (kernel):

- The front takes the first letter of the text, the same letter is added to the zone, and the same front stands behind it
  (`Copier`). This is proved for the fronts `0 u`, `0 u 0 u`, `0 uv 101`, `0 u 0 uv 101` and `0 u 0 uv 1010 uv 1010 uv 1010 u`.
- So a text of **any length** is laid down as new zone **letter by letter and unchanged** (`copies`), whatever the zone holds and
  whatever lies behind the text, as long as what lies behind sends the head back each time it comes: twice for a `u`, three times for a `v`.
- A sixth front, `0 uv 101 v 101 v` and so on, holds one letter and gives it out when it takes the next. It copies as well, one letter
  behind (`carry_carries`, `carries`).

Measured in 3 * 10^9 steps (`c/copy.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`): the six fronts lay down nearly every letter of the large zones.

| machine | zone | letters | laid down by a front |
|---|---|---|---|
| `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` | until step 7.1 * 10^7 | 582 | 577 |
| | until step 2.55 * 10^9 | 3,847 | 3,843 |
| | at 3 * 10^9, still growing | 804 | 193 |
| `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` | until step 1.21 * 10^8 | 798 | 790 |
| | at 3 * 10^9, still growing | 4,068 | 4,067 |

So the zone's edge makes no new text. In the text behind it there are more pieces such as `0`, `101` and `1010` between the letters, and
every change of the text must happen there. `py/fronts.py` in the same folder writes the Lean file.

Not known: which letters reach the front, and how long the part behind it keeps sending the head back. The theorem takes that as its assumption.
A swap of two neighbouring letters in an old zone sometimes changes nothing in the length and the time of the next epoch (10 of 28 swaps in one test), and
sometimes everything after it, so the inner pieces do not simply copy.

## When inner pieces meet (25 December 2026)

Behind the zone comes an inner part with many short pieces between the letters, then a long run of `u`, then the other end of the
tape. Just after 10^9 steps (`c/pieces.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`): zone 13,547 cells, inner part 2,500 cells, then
`u` 1,154 times.

Proved in `lean/Meet.lean` (kernel):

- **Copying fronts never meet.** A front lets exactly as many trips of the head through as come in, two for each `u` it moves and
  three for each `v` (`Transit`, for the five fronts `frontA` to `frontE`). So while the outer of two fronts takes the letters `p` from the text
  between them, the inner one adds letters `q` of the same cost, and the cost of the text between them stays the same (`keep_distance`, `distance`).
- **A front that reaches a single `101` makes two new letters `v`** (`meeting`). For every i, in two trips,
  `0 u u^(i+2) 101 u` becomes `v v u^i 0 u 0 u`. The `101` is used up, and there is one front more. The rest behind it can be anything
  that sends the head back twice.

So the second rule is one source of the `v` in the text, and fronts only carry them outward.

Tapes put together at random (`pieces random`): from the pieces `u`, `v`, `0`, `101`, 6 of 8,000 tapes halt within 3 * 10^5 steps. From
`u`, `v`, `0 u`, `101 u`, `1010 u`, none of 8,000 halts within 10^6 steps. The run's own tapes also hold other combinations, such as `101 v`.

Not known: the rule when letters `v` stand between the front and the `101` (several different things happen, and in some cases the head goes
back into the zone), the other pieces such as `0101 v 100`, and what happens at the far end of the run of `u`. Whether the machine halts
stays open.

## Short pieces do not separate this machine from a halt (25 December 2026)

The question: is there a set of tapes, described only by which pieces of K cells may occur, that contains the machine's own tapes, is closed
under the run, and never halts? That would prove that the machine runs forever.

For K up to 30 there is none. `c/grow.cpp` (in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`) looks at the tape at its visits: head at the left end, state C
(in the letters of that machine), the end reading `11100100`. It collects the pieces of the first 3 * 10^7 steps, joins allowed pieces to random tapes,
runs each for 10^5 steps, and adds every piece seen at its visits. Each added piece is forced: a closed set of this kind that contains the
real tapes must contain it too. So one halting tape is enough. The last 60 cells of the tape are kept exactly, so the
far end is not the cause.

| Start | K | Seed, seconds | Random tapes | Tapes that halt | Contexts (last K-1 cells) at the end |
|---|---|---|---|---|---|
| `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` | 30 | 7, 150 | 160,696 | 48 | 50,913 |
| same | 30 | 1, 400 | 424,536 | 0 | 49,910 |
| `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` | 30 | 7, 200 | 201,913 | 20 | 49,969 |
| same | 30 | 1, 400 | 354,874 | 0 | 51,261 |
| same | 27 | 8, 400 | 436,524 | 142 | 28,399 |
| `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` | 36 | 7, stopped early | 218,700 | 0 | 185,972 |


A set for a smaller K is also a set for a larger K, so a halt at K rules out every smaller K as well. No halt in a row proves
nothing: the tapes are samples and the sets were still growing. For K = 36 the question is undecided. The 21 halting tapes printed were replayed
with a second simulator and halt after the same number of steps.

What goes wrong: 8 of the 12 halting tapes looked at for K = 30 (second machine) and all 3 printed for the first contain the word `1000010101000`. The real
tape showed it at none of the 4,334 visits in the first 10^8 steps (both machines together). So what keeps the real tape away from it
reaches further than 30 cells. This fits the earlier result that the last 8 runs of gaps are not enough either.

This is a computation, not a Lean proof. Longer pieces (undecided from 31 cells on), or a description that counts something along the whole tape, are not excluded.

## Why the word 1000010101000 stays away (25 December 2026)

Most of the halting tapes found above contain `1000010101000`; the real tape does not. Everything here is measured, nothing is proved
(`c/after.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, letters and orientation of that machine).

**On the real tape `10000` is always followed by `01000101` or `10110001`.** That holds at every visit in the first 2.5 * 10^11 steps of both
machines (111,608 and 115,764 visits, tapes of about 370,000 and 382,000 cells). The word needs `10000` followed by `10101000`.

**This depends on how well the text fits together from place to place.** Real tapes from three times were changed, then run for
3 * 10^5 steps. The table counts the tapes in which some trip of the head leaves another text behind `10000`.

| Change to the real tape | Tapes | Another text behind `10000` | The word itself |
|---|---|---|---|
| none | 10,000 | 0 | 0 |
| right end cut at a random place | 10,000 | 3 | 1 |
| new left end (header, `u u u`) attached at a random place | 10,000 | 761 | 27 |
| the same, attached right behind a letter `u` | 10,000 | 0 | 0 |
| that, and 6 joins to other real text where the last 6 cells agree | 10,000 | 27 | 22 |
| 9 cells agree | 10,000 | 4 | 3 |
| 14 cells agree | 10,000 | 0 | 0 |
| 24 cells agree | 10,000 | 1 | 0 |

So a break comes from a bad fit: an end attached in the middle of a letter, or a join that agrees in only a few cells. The order in which good
pieces follow each other hardly matters. In 18 of 20 cases taken apart in the halting tapes, the word was made from `10000101101`, which is already a text that the
real tape does not show.

**What this does not give.** No exact rule was found. Even with 24 cells of agreement one tape in 10,000 broke, which fits the earlier result: no list of
allowed pieces of up to 30 cells is closed. So the text of the real tape may be safe by a rule of longer reach, or the word may be very rare rather
than impossible. The runs cannot tell these apart, and whether the machine halts stays open.

## One side only sends a fixed signal (26 December 2026)

Write down every crossing of the gap between the cells 0 and 1 (the run starts at cell 0): its direction and the state after it.

Proved in `lean/Signal.lean` (kernel, written by `tools/signal/gen_signal.py`; the general part is `tools/lean/TM/Signal.lean`):

- **The list is periodic after a lead-in** (`signal`, `signal_period`). After 248 crossings it repeats the same 102 crossings, 51 out of the
  irregular side (left) and 51 into it. This holds for every number of steps. If the machine halts, or stops coming back to the gap,
  the list ends there, but it never differs from the periodic one.
- **The right side gains six cells a period** (`again`). Its tape is a fixed end, one word of six cells repeated n times, and a fixed rest.
  The proof follows the head through it for every n.

So the left side is a machine of its own: it gets a fixed periodic input at one end and rewrites its own tape. Whatever decides whether the machine
halts is in how that side reacts to a known input.

How the proof goes: on the irregular side the last three crossings of a gap are enough to say which crossing can come next (79 cases in all).
With this, the three cells next to the start always answer as the signal says. Nothing else about the irregular side is used.

The theorem says nothing about halting: the 79 cases also allow the halting move. `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` has the same
theorem with left and right exchanged and its own lead-in.

## The stored text does not seem to matter, and the signal settles everywhere (28 December 2026)

Measured, nothing proved. Letters and orientation of this machine; both machines have the same table.

- **Every cell settles on the same period.** The crossings at the start cell repeat after 102 (proved, `lean/Signal.lean`). The same is seen at each of the first
  2,000 gaps on the irregular side, for both machines: a lead-in, then period 102 up to 10^10 steps. The lead-in grows by about 16 crossings per cell.
  This is probably the row of `u` at the far end taking over cell after cell; the part before it stays irregular (`tools/signal/depth.cpp`).
- **What a stage starts from.** Right after an opening the tape is `01001`, the old zone in the opened letters `U = 001011` and `V = 0001001`, a short middle piece, a row
  `u^n`, and `10101011000101`. At step 70,715,160 that is 577 letters, 602 cells and n = 320. The twin has the same form at step 120,929,777.
- **The text looks random.** In a zone of 5,357 letters (twin, step 4.8·10^9) every word of up to 6 letters occurs, and nearly every word of 8 (253 of 256). So no rule about short
  words of letters holds for it, and the way from one text to the next is not a simple substitution.
- **No text tried leads to a halt** (`c/any_text.cpp`). Without a middle piece: all 98,280 tapes with a text of up to 11 letters and n up to 24, 3·10^5 steps each, and
  5,564 random texts of 60 letters, 2·10^6 steps each. With the real middle piece: 23,055 random texts of 20 letters (5·10^5 steps) and 10,662 of 60 letters (2·10^6). With the middle
  piece cut and joined at random places, 4 of 10,604 halt. So a halt needs a bad middle piece, not a bad text.
- **Forgetting repeats is not enough** (`c/grow_collapsed.cpp`). A description by the last K cells fails up to K = 30 (see above). One idea was that it loses its place in long rows such as
  `u^n`. So here every repeated word of at most P cells is cut down to C copies first. Every addition to the set is forced, so one halting tape rules the setting out:

| K | C | P | random tapes | halting |
|---|---|---|---|---|
| 30 | 2 | 7 | 5,281 | 30 |
| 40 | 2 | 7 | 4,110 | 30 |
| 60 | 2 | 7 | 3,584 | 30 |
| 50 | 2 | 14 | 3,205 | 30 |
| 24 | 3 | 7 | 14,044 | 30 |
| 30 | 3 | 14 | 45,100 | 30 |
| 40 | 3 | 7 | 72,832 | 7 |
| 30 | 4 | 7 | 82,958 | 0, undecided |

      g++ -O2 -march=native -o any_text c/any_text.cpp && ./any_text all 9 24 3e5 && ./any_text random 5000 60 2e6 8 2        # 1 minute
      g++ -O2 -march=native -o grow_collapsed c/grow_collapsed.cpp && ./grow_collapsed 30 2 7 50 1                            # 1 minute
      g++ -O2 -o depth ../../tools/signal/depth.cpp && ./depth 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- L 1e10 2000 102       # 1 minute

A statement to aim for: `01001`, any text, `u^n`, `10101011000101` never halts, for every text and every n. The next section says how far that got.

## Any text, and a middle piece that is not preserved (28 December 2026)

Aim: prove that every stored text is safe because the middle piece next to it is kept from stage to stage. Measured, nothing proved. **The middle piece is not kept,
and no rule for it was found.** Tools: `c/stages.cpp`, `c/closure_repeats.cpp`.

- **It stays short on the real tapes**, while everything else grows about sixfold a stage:

| machine | opening at step | letters | middle piece, cells | row `u^n` | whole tape, cells |
|---|---|---|---|---|---|
| `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` | 1,534,531 | 68 | 260 | 44 | 972 |
| | 4,314,893 | 83 | 650 | 73 | 1,634 |
| | 70,715,160 | 577 | 602 | 320 | 6,171 |
| | 2,550,127,029 | 3,845 | 593 | 1,925 | 36,480 |
| `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` | 4,028,463 | 94 | 431 | 83 | 1,555 |
| | 120,929,777 | 800 | 279 | 435 | 7,993 |
| | 4,794,560,142 | 5,375 | 533 | 2,566 | 50,004 |

- **It is a different piece each time.** 18,293 stages from random texts without a middle piece gave 3,349 different ones. Their median length is 197, 285, 333 and 433 cells for texts of
  6, 12, 20 and 40 letters, so it is not bounded in these samples. None of these runs halted. The tape ends in `10101011000101` or `1010100010110001011000101`.
- **One changed letter changes everything.** For three texts of 24 letters and each single letter in them, the new text agreed with the old one in at most the first 4 and the last 4
  letters, and its length changed as well (from 55 to 556 letters in one case). So the next text is not made letter by letter from the old one.
- **Junk halts early or not at all.** With 40 random cells in the middle, 3,061 of 37,594 tapes halt within 3·10^5 steps, all but 8 of them before step 177,147. Of 3,690 such tapes run for
  6·10^6 steps none halts after step 531,441. With 100 and 300 random cells the halts come later, as the head needs longer for its first ways through. After that no halt was
  seen. A proof would have to say what this first passage removes.
- **A memory that counts in steps of 6 is better, but not closed.** Cutting repeats by 6 cells at a time (words of 1, 2, 3 or 6 cells) keeps the counts modulo 3 and 2. In
  `c/grow_collapsed.cpp` K = 30, C = 3 then gave no halt in 48,388 random tapes. The full test, with such a memory on both sides of the head, does reach a halt:

| K on both sides | C | situations when the halt is found |
|---|---|---|
| 18 | 2 | 244,682 |
| 24 | 3 | 1,927,415 |
| 30 | 3 | 8,400,919 |
| 36 | 3 | 51,938,397 |

  For K = 42 and 60 with C = 2, and K = 48 with C = 3, 6·10^7 situations were not enough to decide. The number grows four- to sixfold for 6 more cells, so larger memories look out of reach.

      g++ -O2 -march=native -o stages c/stages.cpp && ./stages sample 6 0.5 4 2000 4 && ./stages flip 24 12 2 && ./stages junk 40 3000 1 3e5     # 1 minute
      g++ -O2 -march=native -o closure_repeats c/closure_repeats.cpp && ./closure_repeats 30 3 30 3 60                                        # 10 s
      ./grow_collapsed 30 3 6 50 1 6                                                                                                       # 1 minute

Is it the first passage of the head that makes a tape safe? The next section says no.

## Tapes that the head has worked over can still halt (28 December 2026)

Measured and computed, nothing proved.

- **No number of passes seen makes a tape safe** (`c/worked_over.cpp`). Of 60,000 random tapes of 60 cells with blank outside, 36,885 halt within 10^5 steps, and 36,060 of those while some cell of the tape has not been
  visited yet. But some halt later, one after every cell had been visited at least 39 times (step 10,594). So "what the head leaves behind after n passes" still contains
  halting tapes for n up to 39, and the first passage only explains most halts, not all.
- **Remembering who wrote a cell does not close either.** `c/closure_repeats.cpp` with a last argument H lets each cell carry the last H states that wrote it. All 12 settings tried reach
  a halt: H = 1 with the nearest 6, 8 and 12 cells exactly, and with 12, 18 and 24 cells and 1 copy of a repeat kept, 18 cells and 2 copies, 24 cells and 3 copies; H = 2 with 8 cells exactly, 12 and 18 cells and 1 copy; H = 3 with
  12 cells and 1 copy.

      g++ -O2 -march=native -o worked_over c/worked_over.cpp && ./worked_over 60 60000 1 1e5
      ./closure_repeats 18 2 18 2 60 1

The random tapes here have no row `u^n` at the far end. Whether that row is what protects the real run is not known.

## What is open, next steps

The question itself. The settled zone is understood; the rules of the part between the zone and the right end are not.

**Later**: set aside after the first pass.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 18, history 1 up to width 20, history 2 up to width 16, history 3 up to width 18, LRU history up to width 6 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..7; n = 8 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 1 two left, 1 left, 1 under the head.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---/lean/check.sh
python3 holdouts/1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---/py/rules.py     # rewrites lean/Rules.lean
python3 holdouts/1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---/py/turns.py 3e6 50
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---`](../1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---/README.md): rename A→E, B→B, C→C, D→D, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->
