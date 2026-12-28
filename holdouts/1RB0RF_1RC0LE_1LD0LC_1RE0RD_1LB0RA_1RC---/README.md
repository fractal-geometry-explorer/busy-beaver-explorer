# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---

A sea of `10` grows at the left end (3 copies per left turn) next to an irregular part of runs of `01` and `10` that the head
zigzags through and rewrites; the irregular part grows too. It halts only from `A>1 1` (proved in Lean), never seen in the
run, but tapes one flipped cell away from the real ones often halt. Halting is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1RC | 0LE |
| C | 1LD | 0LC |
| D | 1RE | 0RD |
| E | 1LB | 0RA |
| F | 1RC | --- |

## What it does

**The tape** each time the head steps off the left end (state C, then D one cell further; `c/dump.c`, `py/words.py`):

    1 000 (10)^3 010 (01)^5 (10)^N  [irregular part]

| left turn | steps | N | irregular part (cells) |
|---|---|---|---|
| 31 | 3.8·10^5 | 66 | 375 |
| 151 | 1.7·10^7 | 426 | 2,275 |
| 601 | 2.6·10^8 | 1,776 | 8,433 |
| 1,241 | 10^9 | 3,696 | 15,560 |

N grows by 3 per left turn (the left end by 2 cells), the irregular part by about 12.5 cells per left turn. The earlier
description "a chaotic middle zone of about 470 cells" was one moment (2.9·10^6 steps): the zone is not bounded.
The irregular part is runs `(01)^k` and `(10)^k` with a single extra 0 or 1 between them and a few longer words
(`1011010`, `0100101010`, `0010101`); at 10^9 steps 490 of the 530 runs `(01)^k`, k ≥ 3, have k divisible by 3.
At a right turn the tape reads `1 0 1 0^3 1^2 0 1 0^3 … (1^2 0 1 0^2)^k …`.

**The zigzags (proved, `lean/Rules.lean`).**

| rule | from | to | what it does |
|---|---|---|---|
| `l_sea` | `L (10)^n C> 10 R` | `L C> 10 (01)^n R` | Leftward sweep over the sea: C carries 10 and turns each 10 into 01. |
| `l_101` | `L (101)^n C> 1 R` | `L C> 1 (001)^n R` | Leftward: C turns each 101 into 001. |
| `r_word` | `L D> (010101)^n R` | `L (110100)^n D> R` | Rightward: D turns each 010101 into 110100. |
| `l_word` | `L (1011010)^n B> 01 R` | `L B> 01 (0100101)^n R` | Leftward: B, carrying 01, turns each 1011010 into 0100101. |

Between two left turns the left part of the tape is unchanged and the far right part is the old one moved 18 cells right
(`py/observe.py shift 3000000 L`); the head reaches the left end only 1,241 times in 10^9 steps.

## The settled zone at the right end (25 December 2026)

Read from the right end inward, the tape at a visit is the header `11100100`, then a word in two letters, `u = 101100` and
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

Measured (`c/zone.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 4, 10^8 steps): the end moved by 3 cells at 1,981 of 2,014
visits, the inner edge was back at the same cell after two visits 1,087 of 2,013 times, and `Ret` held at 2,007 of 2,015
visits when the last two letters at most are counted to the rest. At the other 8 (steps 10,739, 56,885, 90,355, 183,169, 853,212, 877,907, 4,019,532 and 4,093,392) the head goes deeper
into the zone. The large ones start a new epoch: the old zone becomes the text that is being rewritten and a new
zone starts from nothing. Epochs begin near steps 4.03·10^6, about 10^8 and about 4.8·10^9. At 1.7·10^10 steps the zone had 6,146 letters.

**Can it halt inside the zone?** No, by the theorem. A halt can only come from the rest, or from a trip that opens the
zone. 202 tapes with random letters in the zone, each run for 3·10^7 steps through an opening, gave no halt. Searches for
a closed tape language (automata learnt from which tapes halt, and windows of up to 24 cells) did not close, so whether
the machine halts is still open.

## How the stored text is opened (25 December 2026)

On its way out to the right end the head carries the header `1110010` through a crossed text. What happens depends on the
distance from the header to the next `00`, counted mod 6 (`lean/Opening.lean`, kernel, for every text):

| cells before the next `00`, mod 6 | what happens | theorem |
|---|---|---|
| 0 | the text is put back, 3 cells further out | `outward` (`Zone.lean`) |
| 4 | the text is opened: every letter stays in its place and gets a new spelling, `u = 001011`, `v = 0001001` | `opening` |
| 2 | the head meets a wall and is sent back; the text it passed moves out 3 cells and the wall is used up | `wall_visit` |

In Lean the opened letters are cut one place over (`010110`, `0010010`). A wall is `010010`, read outward, and becomes
`101`; a second kind, `0010010`, becomes `0101` (`wall_visit₂`). Both take 148 steps, plus 102 for every letter passed.

Measured. At the visit of step 4,019,532 the text is opened: 71 of the 95 letters, 22 of them `v`, are then on the tape in the new
spelling at the same cells, and the outer letters are already being rewritten. From there the head eats the opened text
from its outer end. In 10^8 steps the head turned back 9,294 of 12,879 times (72%) at the end of the tape or at one of the two
walls (2,031, 5,382 and 1,881; `c/walls.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 4, trips of more than 30 cells).

Not known: the other turning points, and what new text an opened text gives (partly answered below: a front copies text into the zone). No simple rule
from old letters to new ones was seen: the part between the new zone and the opened text spreads until it covers all of it,
and trips of very different lengths cross it.

## How new walls are made (25 December 2026)

Proved in `lean/Walls.lean` (kernel, for every text; words are read from the right end inward):

| step | rule | theorem |
|---|---|---|
| 1 | on its way in the head meets the gate `0101100`, leaves `0101101` and an extra `101` there, and goes back out: the stored text has gained a letter `v` | `birth`, `text_grows` |
| 2 | on the next way in, the extra `101` in front of a letter is written as a wall: `010010` before `u`, `0010010` before `v` | `extra_wall` |
| 1 and 2 | a gate with a letter behind it gives a new letter on this visit and a new wall on the next way in | `wall_made` |

So each `v` made at a gate brings an extra `101`, and that is what turns into a wall.

Measured in 10^8 steps (`c/births.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 4): the gate was used 28,467 times, 19,114 of them with a
letter behind it, and 19,113 of those gave a wall on the next way in. In all, 28,279 walls were written from an extra `101`,
and the head met a wall 31,449 times (so at least 3,170 come about in some other way).

## How gates are made, and the cycle (25 December 2026)

Proved in `lean/Gates.lean` (kernel). A wall that has sent the head back is a `101`. When the head next passes it on its
way out, it leaves a gate `0101100` there, whatever lies beyond (`used_wall_leaves_gate`; two used walls and a `u` leave
two gates, `two_gates`). So the pieces form a loop:

    wall -> used wall 101 -> gate 0101100 -> letter v and an extra 101 -> wall

`cycle` proves one whole round in a case where nothing else comes between: a used wall, any number of letters `u` (at
least one) and a `v`. After 274 + 120 j steps (j + 1 letters `u`) the head is back at the wall it has just used.

Extra `101`s come from three moves: the gate (`birth`), a gate met just after another `101` (`gate_behind_101`), and a
letter `u` passed while a `1` follows the header (`extra_from_header`).

Measured in 10^8 steps (`c/gates.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 4; a piece counts for the rule that wrote its
last cell): 27,972 of 28,467 gates used (98.3%) were left by a used wall. 27,960 of 28,279 extra `101`s written as walls (98.9%) come
from the three moves (19,113, 7,758 and 1,089).

Not known: an order in which these moves follow each other, which is what a proof about halting would need. The loop is
about single pieces; how many are on the tape at once, and where, is not described.

## A halt needs an unsafe fork (25 December 2026)

Proved in `lean/Fork.lean` (kernel). Call the tape right of the head the stored side. A **fork** is a visit in state C with
`011` just right of the head and `0111` ending at the head's cell. Read the cells beyond the `1110` going left. The fork is **safe** if they
begin with `0`, `1100` or `10100`.

- If every fork of the run from blank tape is safe, the machine never halts (`never_halts_of_safe`). So a halt needs an
  unsafe fork first (`halt_needs_fork`).
- The same holds from any tape whose stored side has no `111` and no `1100` (read towards the head), with the head in one
  of 60 local positions, and with anything at all on the other side (`never_halts_of_inv`).

The reason: a halt needs `111` on the stored side. That can only form from a `1100` there, the machine makes such a `1100`
in passing and removes it within a few moves, and only an unsafe fork can turn it into `111`. The proof follows the machine from
each of the 60 positions until it is in one of them again (at most 36 steps); neither side of the tape is bounded.

Measured in 10^9 steps (`c/forks.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 4): 2,742,046 forks, all safe (2,599,500 with
`1100`, 139,620 with `10100`, 2,926 with `0`).

Not known: why every fork is safe. An unsafe fork does not have to lead to a halt, so finding one would not decide the
machine either. But a proof that the left side never offers another word at a fork would prove that the machine never halts.

## The words offered at a fork (25 December 2026)

Proved in `lean/Both.lean` (kernel), sharpening the theorem above. The unread side stays clean as well: read from the head
outward it never has `111` or `0011` (apart from the `111` of a mark `1110`). With both sides clean, only five beginnings
of the word after the `1110` are **dangerous**:

    10001   100101   10101   101101   1101

- A halt needs a fork with a dangerous word (`halt_needs_danger`); a run without one never halts
  (`never_halts_of_no_danger`).
- The danger is real: at a fork with the word `100010100` the machine halts after 99 steps, and with `110101100` after 83,
  whatever else is on the tape (`danger_can_halt`).

Measured in 10^9 steps (`c/words.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 4): of 2,742,046 forks none is dangerous. The
words begin with `0`, `1100` or `10100` only. Looking at 24 cells there are 676 different words, and the number keeps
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

Measured in 10^9 steps (`c/sources.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 4): no source. The head was in state C at `01101` 45,031,456 times
and in state D at `10010` 24,198,853 times, and never with one of the two stored words before it. In state C the two words are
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

Measured in 10^9 steps (`c/gaps.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, start state 4; every 16th mark, the 40 gaps nearest to the head): at
10,653,677 marks the word `11010010` is not stored anywhere at the marks k and K, neither at the top nor deeper.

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
tape. Just after 10^9 steps (`c/pieces.cpp` in the folder of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`): zone 12,063 cells, inner part 3,493 cells, then
`u` 1,233 times.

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

## Halting

Proved (kernel, `lean/Halt.lean`): F1 is the halting transition and F is entered only by A1 (0RF), so one step before any
halt the machine is in state A on a 1 with a 1 to its right (`prehalt`); if the run never shows `A>1 1` the machine never
halts (`nonhalting_of_no_A11`); `A>1 1` halts (`halts_of_A11`).

Measured: no halt in 5·10^10 steps (`c/dump.c`). In 10^9 steps A reads a 1 388,832 times, never with a 1 on its right
(`c/prehalt.c`).

First test of the closed-set method, "do neighbours halt?" (`c/pert.c`): **yes.** Real tapes at left turns 150, 500, 1000,
200 random changes of each kind on each, 3·10^6 steps:

| change | halts of 600 |
|---|---|
| one cell flipped | 83 |
| one cell deleted | 15 |
| a 0 inserted | 1 |
| a 1 inserted | 13 |
| two cells flipped | 148 |

So a domain "all tapes of this shape" cannot be closed; a proof has to use the exact structure of the real tapes.

## What was tried, and what was not

- The closed tape language over windows of runs (`py/rlectl.py` of the sibling folder
  `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---`), K = 2..7 runs: a halting abstract configuration every time.
- Not done: an accelerated simulator, the rules of the irregular part, a node-and-remainder search. There is no bounded
  zone to use as a node (see the table), so the closed-set method of ids 65826 and 11019 does not apply as it stands.

## One side only sends a fixed signal (26 December 2026)

Write down every crossing of the gap between the cells -1 and 0 (the run starts at cell 0): its direction and the state after it.

Proved in `lean/Signal.lean` (kernel, written by `tools/signal/gen_signal.py`; the general part is `tools/lean/TM/Signal.lean`):

- **The list is periodic after a lead-in** (`signal`, `signal_period`). After 204 crossings it repeats the same 102 crossings, 51 out of the
  irregular side (right) and 51 into it. This holds for every number of steps. If the machine halts, or stops coming back to the gap,
  the list ends there, but it never differs from the periodic one.
- **The left side gains six cells a period** (`again`). Its tape is a fixed end, one word of six cells repeated n times, and a fixed rest.
  The proof follows the head through it for every n.

So the right side is a machine of its own: it gets a fixed periodic input at one end and rewrites its own tape. Whatever decides whether the machine
halts is in how that side reacts to a known input.

How the proof goes: on the irregular side the last three crossings of a gap are enough to say which crossing can come next (79 cases in all).
With this, the three cells next to the start always answer as the signal says. Nothing else about the irregular side is used.

The theorem says nothing about halting: the 79 cases also allow the halting move. `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` has the same
theorem with left and right exchanged and its own lead-in.

## The stored text does not seem to matter (28 December 2026)

Measured, for both machines of this table; the details are in the README of `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`. Each of the first 2,000 gaps on the irregular side ends
up with the same period of 102 crossings. A stage starts from a random-looking text in two letters, a short middle piece and a row `u^n`. None of 98,280 short and
5,564 longer random texts without a middle piece leads to a halt. A description that forgets repeated words does not close either.

## For later

Find the rules that rewrite the irregular part (what a zigzag does to runs `(01)^k 0 (01)^m`), and the property the real
tapes share (run lengths divisible by 3 is the first candidate). Then see whether the irregular part is a stack of regions
that each follow a few counters.

## Files

| path | what it is |
|---|---|
| `lean/Rules.lean` | the sweep rules, generated by `py/rules.py` (kernel-checked) |
| `lean/Zone.lean` | the settled zone at the right end (kernel, hand-written) |
| `lean/Opening.lean` | opening the stored text, and the walls (kernel, hand-written) |
| `lean/Walls.lean` | how new letters and new walls are made (kernel, hand-written) |
| `lean/Gates.lean` | how gates are made, and the cycle of walls and gates (kernel, hand-written) |
| `lean/Fork.lean` | a halt needs an unsafe fork (kernel, hand-written) |
| `lean/Both.lean` | both sides stay clean, and the five dangerous words (kernel, hand-written) |
| `lean/Source.lean` | the four sources of a dangerous fork (kernel, hand-written) |
| `lean/Gaps.lean` | the stored side as a list of gaps, and the one stored word a halt needs (kernel, hand-written) |
| `lean/Period.lean` | dangerous stored words come in families with period 3 (kernel, hand-written) |
| `lean/Flip.lean` | every move flips the cell it reads (kernel, hand-written) |
| `lean/Copy.lean` | fronts copy text into the settled zone (kernel, written by `py/fronts.py` of the twin) |
| `lean/Meet.lean` | fronts keep their distance; a front and a single `101` make two letters `v` (kernel, hand-written) |
| `lean/Signal.lean` | the crossings next to the start cell are periodic (kernel, written by `tools/signal/gen_signal.py`) |
| `lean/Halt.lean` | the halting pattern `A>1 1` (kernel, hand-written) |
| `py/rules.py` | writes `lean/Rules.lean` with `tools/py/bbtools/symtm.py` |
| `py/observe.py` | turn tapes, block lists, shifted comparisons, head path, pre-halt counts |
| `c/dump.c`, `py/words.py` | the tape at every left-end event, with repeated words bracketed |
| `c/pert.c` | halting test on perturbed real tapes |
| `c/prehalt.c` | entries into the halting state over 10^9 steps |

## Status

Open. Lean, kernel only (`lean/check.sh`): the halting configurations (`step_none_iff`), no halt in 10,000 steps
(10,000,000 by `native_decide`), four sweep rules, and "halt only from `A>1 1`". C: no halt in 5·10^10 steps.
Notes: project file `g09-resets/notes.md`.

## First look

Growth class **sqrt/sqrt** (left: sqrt, exponent 0.508; right: sqrt,
exponent 0.489). After 1,000,000,000 steps: 22,977 cells visited (1,730 left of the
start, 15,244 right), 11,090 ones.

- left, step 975,035,185: `C>0 0^3 1 0 1 0 1 0^2 1 0^2 1 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- left, step 993,278,441: `C>0 0^3 1 0 1 0 1 0^2 1 0^2 1 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 976,755,848: `1 0 1 0^3 1^2 0 1 0^3 1^2 0 1 0^3 1 0 1 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 `
- right, step 992,548,207: `1 0 1 0^3 1^2 0 1 0 1 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 `

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 20, history 1 up to width 20, history 2 up to width 20, history 3 up to width 18, LRU history up to width 6 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Does the run meet its mirror twin's? (7 December 2026)

`1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` is this table mirrored and started in state E, and DeepMind's step map
is the same for both, word for word (`holdouts/DEEPMIND_NEW_REDUCTIONS.md`). If one run ever reached a configuration
of the other, at any two times, the two runs would agree from then on and the two halting questions would be one.
`py/orbitmeet.py` (with `c/orbitmeet.c`) tests this on events that depend on the configuration only (the head in
state C with nothing but 0 at or left of it), so a shared configuration would give shared events from then on:

- to 2·10^11 steps of each run (16,601 and 15,333 events), no event configuration of one run equals one of
  the other (64-bit hashes of the whole word, compared across all pairs of times);
- the right ends differ for good: in each run the last 3000 cells of the word are the same at every event from about
  2·10^8 steps on (from event 570 of 2,012 for this machine and event 484 of 1,933 for the twin, to 3·10^9 steps),
  although the right end keeps growing, and the two frozen words differ from the 39th cell from the end on.

So the two runs carry two different right-end words that stay the same while the tape grows, and as long as that
holds they cannot meet. Proving that the right end only ever grows by the same pattern would make "the twins never
share a configuration" a theorem; it would not decide either machine. This closes item 49 of
leads-50-20261207 (lower odds) as a negative result: the two questions stay separate.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: E with 1 under the head, 1 right, 1 two right.

## Pages

- [`pages/holdouts/1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---/explainer.html`](../../pages/holdouts/1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---/explainer.html)
- [`pages/holdouts/1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---/proof-status.html`](../../pages/holdouts/1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`](../1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---/README.md): rename A→E, B→B, C→C, D→D, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->
