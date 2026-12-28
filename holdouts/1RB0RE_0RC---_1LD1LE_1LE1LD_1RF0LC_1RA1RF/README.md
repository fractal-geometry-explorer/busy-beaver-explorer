# 1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF

bbchallenge id 75625. A binary word written in 4-cell letters 1110 and 1111; every leftward sweep replaces it by its running parity (XOR from the right), so the space-time diagram is Pascal's triangle mod 2 (Sierpinski triangles), in epochs that each grow the tape by about 1.75.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 0RC | --- |
| C | 1LD | 1LE |
| D | 1LE | 1LD |
| E | 1RF | 0LC |
| F | 1RA | 1RF |

## What it does

Letters `u = 1110`, `v = 1111`. Between sweeps the tape is a word in `u` and `v` (blocks `1^(4k+3) 0`) plus a short
fixed end on the right. Step 2,003,981:

    u^3 v u v^2 u v u v u^3 v^2 u v u v u v^2 u^2 v^3 u v^2 u v^3 u v u^3 ...   (about 650 letters)

**Leftward sweep = running parity** (proved, `lean/Rules.lean`). The head is in D (even) or C (odd) on the last cell
of a word `111x`:

| state | letter | writes | next |
|---|---|---|---|
| D | u = 1110 | 0101 | C |
| D | v = 1111 | 1111 | D |
| C | u | 1111 | D |
| C | v | 0101 | C |

so behind the head is the running XOR from the right (u = 1), written as 1111 (even) / 0101 (odd). Iterating the
running XOR gives Pascal's triangle mod 2: the Sierpinski triangles of the space-time diagram.

**Epochs** (observed, `c/epochs.c`). The head bounces between the left end and an inner wall that moves left; the
zone between them is rewritten every bounce, the tape right of the wall is frozen; when the zone closes, a full
crossing starts a new epoch.

| step | left end | right end |
|---:|---:|---:|
| 47,799 | 374 | 47 |
| 145,962 | 703 | 58 |
| 487,979 | 1,319 | 69 |
| 1,427,948 | 2,265 | 80 |
| 4,277,179 | 4,020 | 91 |
| 13,419,889 | 7,237 | 98 |
| 40,483,837 | 12,641 | 109 |
| 124,076,294 | 22,085 | 112 |
| 383,276,545 | 38,918 | 115 |
| 1,162,585,978 | 68,091 | 130 |

## Twin

`1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` has identical configurations at 12 of the 13 epoch starts up to
1.7·10^9 steps (about 1.5 times later); see its folder.

## The tape as a list of blocks (F11, 13 November 2026)

Read the tape as blocks of 1s separated by single 0s. Every meeting of the head with a block or a separator is one of
the rules of `lean/Blocks.lean` (kernel; written by `py/blocks_rules.py`):

| going | situation | what happens | rule |
|---|---|---|---|
| right, F | a block | crossed | `f_block` |
| right, F | separator, then a block of one cell | separator filled, the cell erased, the next separator filled, F goes on: the blocks on both sides gain a cell each | `f_single` |
| right, F | separator, then a block of two or more | **turn**: the block on the left gains two cells, the block on the right loses two, the head leaves in D | `f_turn` |
| right, F | `0 0 0 1` | filled | `f_three_zeros` |
| right, F | `0 0 0 0` (right end) | writes `1011`, leaves in E | `f_end` |
| right, F | `0 0 1` | **halt** | `halt_F` |
| left, D | a block | crossed and kept; the separator after it is filled and the next block is entered in E | `d_block`, `d_sep` |
| left, E | a block | every second cell erased (the block becomes blocks of one cell); if its length is odd the next separator is filled and the next block is entered in D, if even E reaches the separator and turns right | `e_pairs`, `e_last`, `c_sep`, `c_last`, `e_turn` |

So a leftward pass keeps and breaks up blocks in turn (that is the running parity of `lean/Rules.lean`, a block
`1^(4k+3) 0` being the word `v^k u`), and a rightward pass merges what was broken, until it meets a block of two
or more cells and turns there.

`python3 py/blocks.py 100000 4016 70` prints the block lists at every turn. What they show (observed, one epoch
followed turn by turn, steps 4,104 to 7,890):

- **Growing phase.** The head bounces between the left end of the tape and a turning place that moves right, 2 to 20
  cells per bounce, eating the blocks beyond it two cells at a time (27, 20, 24, 28, 32, 49, 53, 73, ... 155 cells
  from the left end). At each turn on the right the zone is a list of blocks `1^(4k+3)` (the last one a cell
  longer); at each turn on the left it is blocks `1^(4k+1)` separated by odd numbers of one-cell blocks.
- **Crossing phase.** When the turning place reaches the right end of the tape, the head crosses back to the left end
  in short bounces (8 to 28 cells wide), leaving behind it blocks of 3 and pairs `1, 5` (the 4-cell words `1110` and
  `1011`), which the next growing phase eats.

## Halting

Only B1 halts; B is entered only from A0 and A only from F0 (`1RA`). So the machine halts exactly on `F> 0 0 1`:
`halt_F` (`lean/Blocks.lean`) and, for the converse, `halt_route` (`lean/Route.lean`: two steps before any halt the
machine is in F on `0 0 1`). An earlier version of this page said `F> 1 0 1`; that was wrong (F on a 1 stays in F).

One way to put `0 0 1` on the tape is a turn at a block of exactly two cells that has another block after it
(`turn_two`): the turn erases the block and leaves its separator next to the next one. In the run from blank tape
(`c/turns.c`, 10^10 steps, 139,833 turns of F):

- every turn was at a block of odd length (3: 36,463 times; 5: 46,436; 7: 19,254; 9: 20,280; ...), except 22 turns
  at a block of exactly two cells, and each of those was the last block of the tape, with blank tape after it;
- F met two 0s in a row 42 times, each time at the right end of the tape with only blank cells beyond.

So up to 10^10 steps the question is decided at the right end only, about twice per epoch. This is an observation.
What would make it a proof is an invariant that keeps every block that is turned at odd, away from the right end, and
a description of the right end; neither is proved.

Regular-language deciders tried here (all fail, i.e. their closed sets contain a halting configuration; none of this
says anything about halting): see "Deciders tried" below.

- No halt in 10^10 steps (`c/turns.c`).
- See "Pascal's triangle and Lucas' theorem" below: Lean now proves that an odd frozen block at a right turn halts,
  whatever the zone, and the 2-cell-letter invariant (observed to 10^10 steps) is what rules it out.

## Pascal's triangle and Lucas' theorem (21 November 2026)

**One bounce is one row of Pascal's triangle mod 2 (Lean, every zone).** At a right turn the head is in E just right of
the zone, on the first cell of the frozen tape. The zone is a word `w` in `u = 1110` (1) and `v = 1111` (0) after a
prefix that is empty or one 1. If the frozen tape starts `1 1 1`, then for **every** word `w` (`bounce`,
`lean/Pascal.lean`) the machine is back at a right turn after 8|w| + 6 or 8|w| + 8 steps, with

- the zone `T(w)`: write a 1 after the last letter, then replace each letter by the XOR of it and all letters to its
  right (the running XOR of `w 1` from the right), so the zone grows by one letter;
- the prefix kept if `w` has an odd number of `u`, toggled otherwise;
- the frozen tape two cells shorter.

The pieces: the left sweep in C (odd) / D (even) writes `0101` / `1111` (`sweep`), the left end toggles the prefix
(`lend`), F rewrites `0101` as `1011` going right (`rsweep`), and `1011 1011 ... 11` regroups as `11 1110 1110 ...`
(`regroup`). A frozen block of `2k + 1` cells gives `k` bounces (`bounces`).

**The rows in closed form (Lean, Lucas' theorem).** Number the letters from the right end of the zone (0 next to the
frozen tape) and flip letter 0; then a bounce is "running XOR, then shift by one", so the space-time diagram obeys
Pascal's rule (`diagram`, `lean/Lucas.lean`). After `j` bounces letter `i` of the flipped zone is the XOR of the
flipped starting letters `d_k` with `C(i - k - 1, j - 1)` odd, and by Lucas' theorem that coefficient is odd exactly
when `i - k >= j` and the binary digits of `j - 1` and `i - k - j` are disjoint (`closed_form`; `pascal_rule` proves
Pascal's rule for the bit test from scratch, without Mathlib). Every Sierpinski triangle in the space-time diagram is
an instance.

**What it says about halting: the zone does not matter, the frozen tape does.** Let `m` be the length of the block of
1s under the head at a right turn.

| frozen tape from the head | next | where |
|---|---|---|
| `1^m 0 ...`, m >= 3 | one bounce, m - 2 | `bounce` (Lean) |
| `1 0 1 ...` (m = 1) | halt, F reads `0 0 1`; so any odd m followed by `0 1` halts, whatever the zone | `halts_of_odd` (Lean) |
| blocks `2, b, c, ...` | the zone absorbs `2` and `b`; frozen blocks `c - 1, ...` (if c = 1 the next pair goes too) | `py/frozen.py` (20,000 random zones and frozen tapes) |

So inside a growing phase halting depends only on the parities of the frozen blocks, never on the binary digits of
the zone; those digits matter only through what the crossing phase writes into the frozen tape.

**The invariant that would settle it (observed).** At all 139,833 right turns in E of the first 10^10 steps, the tape
from the head to the last 1 is a word in the 2-cell letters `11` and `01` starting at the head (`c/twoletter.c`).
Then the block under the head has even length and every later block odd length, so the odd case never comes up.
The block under the head had 2 to 4, 6 to 8, 10 to 16 or 18 to 32 cells (dyadic bands, once 62 and once more than 64),
the Sierpinski pattern once more:

| m | 2 | 4 | 6 | 8 | 10 to 16 | 18 to 32 | more |
|---|---:|---:|---:|---:|---:|---:|---:|
| right turns with tape after the block | 36,458 | 46,426 | 19,254 | 20,280 | 14,830 | 2,546 | 2 |

A proof of non-halting would follow from showing that this invariant is preserved. That needs the crossing phase:
there about 60% of right turns happen inside old zone material rather than at the edge of a clean zone, and the frozen tape
is written by the sweeps, so the zone's digits enter. Not proved.

**Even head blocks and walls, in Lean (21 November 2026, `lean/Absorb.lean`).** All for every zone word and prefix:

* `absorb`: frozen tape `1 1 0 1^(4k+1) 0 1 R`: the head block and the next block are absorbed; the next right turn has
  the clean zone `tmap ws`, `v^k`, `u` and E on `R` (the third block, one cell shorter).
* `absorb3`: frozen tape `1 1 0 1^(4k+3) 0 1 R`: the same, but the zone comes out `tmap ws`, `v^(k+1)` and then a *wall*
  `1 0` next to the head, two cells out of step with the letters.
* `wbounce`: a bounce against a walled zone is the running XOR of the word with a `0` appended (`smap`), the wall stays
  and the head block loses two cells. `halts_of_odd_wall`: an odd head block followed by `0 1` still halts.

With `bounce` and `halts_of_odd` from `Pascal.lean` this covers every right turn in a clean or walled zone except two:
a 2-cell head block followed by an even block (which the observed invariant rules out), and an even head block
meeting a walled zone. That case is settled below ("Walls are letters"): with 2-cell letters a wall is an ordinary
letter and the sweep does not turn back early. The crossing phase is what a non-halting proof still needs. The halting shape itself is now known in both zone kinds: an odd head block.

**Walls are letters (21 November 2026, `lean/Wall.lean`).** Cut the tape into 2-cell letters, aligned with the head at
a right turn: `a = 11` and `b = 10` left of the head, `a = 11` and `c = 01` right of it (read from the head outwards,
`b` and `c` are the same two cells `0 1`). A clean zone is a word in `ab` (= `u`) and `aa` (= `v`), and the wall `1 0`
is a single `b`, so a zone with walls anywhere is just a word in `a` and `b`. A frozen tape whose head block is even
and whose later blocks are odd (the observed invariant) is a word in `a` and `c`. All of the following is proved for
every such zone, prefix and frozen word:

| pass | what it does | Lean |
|---|---|---|
| left sweep, C (odd) / D (even) | running XOR of the zone from the right (`b` = 1), writes `a` (even) or `c` (odd); never turns early, always reaches the left end | `sweep2` |
| left end | adds one `a`, toggles the prefix in C | `lend` |
| right sweep, F (even) / E (odd) | running XOR from the left (`c` = 1), writes `b` (odd) or `a` (even); stops at a new right turn at the first place the XOR is odd twice in a row (E reading `a`) | `rsweep2`, `rsw2` |

* `bounce2`: one bounce is the composition, for any zone in `a`, `b` (walls anywhere) and any frozen word in `a`, `c`.
* `wall_even`: the case left open above, an even head block (`1 1 0 ...`) meeting a walled zone, is the instance with
  zone `b` followed by the zone's letters. The sweep does not turn back early; the next turn is given by `rsw2`, and its zone
  is again a word in `a` and `b` (possibly with walls inside, which is harmless now).
* `turn_next`, `not_halts_of_closed`: the next right turn has the same shape, computed on lists by `nxt`, unless the right
  sweep runs past the end of the frozen word into the rest of the tape `R`. So the machine cannot halt before that
  happens, and a set of (zone, prefix, frozen word) closed under `nxt` is a proof of non-halting. Halting needs F on
  `0 0 1`, which this shape never contains.

What this leaves is the right end of the frozen word and the crossing phase. In the first 10^9 steps, 22,747 of the
44,837 right turns have this shape all the way to the left end of the tape; at the others (the crossing phase) the left
side also holds `c` letters left behind by earlier sweeps. There the left sweep stops at the first `c`: C on it turns
right at once, D on it goes on in E, which turns `a` into `b` until it meets a `b` and turns right.

**Every right turn, with the crossing phase (observed, `py/turnshape.py`).** Read the tape at a right turn (E
reading 1 and stepping left) in the 2-cell letters above, plus `o`, a lone 1 that shifts the letter grid by one cell.
Then all 17,758 right turns of the first 2·10^8 steps have one of three shapes:

| left of the head (far to near) | head and right of it | right turns |
|---|---|---:|
| `[o] Z`, `Z` in `a`, `b` (the `o` is the prefix `p = 1`) | `a`, a word in `a`, `c`, then one lone 1 or nothing | 9,005 |
| `[o] Z o Z'`: the same with one more `o` inside the zone | the same | 8,735 |
| as above | E on a lone 1, the last cell of the tape | 18 |

So the rest of the tape `R` in `Turn w p s R` is always blank or a single 1, no part of the zone has two `b` next to each
other, and a crossing is the time between a turn where `nxt` is `none` and the next turn with no `o` inside the zone.
At every turn with no `o` inside the zone the next right turn is the one `nxt` predicts, with the same `R` (8,988
times), or `nxt` is `none` (17 times, and each of those starts a crossing). During a crossing the inner `o` is
the far edge of a short new zone. The old zone beyond it is eaten a few letters per bounce, and the frozen word grows
by as many letters. Most crossings take the zone from hundreds of letters down to about ten.
So halting is possible only inside a crossing (`turn_next` covers every other turn).

What does not close, at this level:

* *Turn-to-turn n-grams.* Use the exact map from one right turn to the next (the machine is run, so nothing is
  approximated between turns). Take as the closed-set candidate every turn whose string of letters (prefix, zone,
  head, frozen word, end) has only length-`k` factors seen at reachable turns. For `k` = 3 to 6, a few hundred short
  members map to turns outside the three shapes (several lone 1s in the frozen tape). Writing the frozen side in
  cells instead of letters and growing the factor set to a fixed point (`k` = 6) reaches an odd head block, which
  halts. The factor sets can't see that a short zone never meets a long frozen word whose blocks have the wrong
  phase.
* *Bounded look at the crossing.* Where a crossing goes is not decided by any bounded number of zone letters next to
  the head (`py/turnshape.py`, part 3). Out of all zones of up to 12 letters, 216 of the 1,024 classes fixed by the 8
  letters nearest the head (plus the state and the end) still contain both outcomes. The crossing reads the whole
  zone, because it sweeps it over and over.

So a proof needs an invariant that ties the zone's digits to the frozen word's, which is the Pascal-triangle structure
again, not a regular language over letters.

**The left sweep of a crossing, in Lean (`lean/Crossing.lean`).** At a crossing turn the zone is `O o N`: a near
part `N`, a lone 1, and a far part `O`. Every letter ends in a 1, so `o` followed by `O` is again `O` in letters,
one cell further out. `Turn2 N O p s R` is this shape. For every `N`, `O`, prefix and frozen word:

* `cross_near`: the left sweep over `N` is `sweep2` (running XOR, no early turn) and reaches `o` in C (odd) or D (even).
* `cross_even`: if the parity is even, D writes 1 over `o` and sweeps `O` in letters to the left end, as in a clean zone.
* `cross_odd`: if the parity is odd, C turns into E on `o`. E turns each `a` of `O` before its first `b` into the
  misaligned pair `1 0` (`erun`), then turns right on that `b`, which becomes `a` (`eturn`).

So one bit, the parity of `N`, decides whether a crossing bounce reaches the left end. Observed at all 2,590
crossing turns of the first 2·10^7 steps: the letter of `O` next to `o` is always `b`, so in the odd case E turns at
once. Neither that fact nor the other observed ones (no `bb` in any part of the zone, `b` next to the head) is kept by
one exact turn-to-turn step on all small shapes. A zone of one or two letters meeting a frozen word of `c`s can put
a lone 1 into the frozen side; the run never builds that combination, but nothing local says why. That is where this
attempt stops.

**Crossing bounces in Lean (`lean/Crossing.lean`).** Write a crossing turn as `Turn2 N O p s R`: near part `N`, the
lone 1, far part `O`. The lone 1 commutes with an `a` (`shift_a`: `1 | 11` and `11 | 1` are the same cells), so `O` can
be taken to start with `b`. All of the following holds for every zone, prefix and frozen word.

* `turn2_odd`: when the parity of `N` is odd, the next turn is `Turn2 W2 (a :: O') p r R`. Here `O = b :: O'`, and
  `W2` and `r` come from the same right sweep `rswL` as in `turn_next`, over `N`'s output, `c` and the frozen word.
* `turn2_even`: when the parity is even, the same holds with the far part replaced by the sweep's output `W1`, provided
  the right sweep crosses the far part's output without turning and arrives in F.
* `far_even`, `clean_even`, `clean_odd`: in the 4-cell letters of `Pascal.lean`, a far part `u ws` always meets that
  proviso. An even bounce turns it into `u (sx true ws)`, the running XOR (Pascal's rule), and an odd bounce removes its
  first `u`. So a clean far part stays clean through every crossing bounce, and nothing in it can stop a bounce.

At all 2,590 crossing turns of the first 2·10^7 steps the far part is clean (`u ws`). A crossing can leave the shapes
only through its near part, by reaching the right end of the tape while the far part is not used up yet. That adds a
second lone 1, or happens right after a turn on the last cell. Small words show both (`py/crossing.py table`). A break
is not a halt: in a search over words with first run 0 to 3, inner runs 1, 3, 5 or 7, last run 1 or 3 and up to four `b`s (not kept), only
1 of the 36 words whose crossing breaks halts within 2·10^5 steps. So what remains is a
race between the odd bounces, which use up the far part, and the near part's growth toward the right end.

**The holdout as a question about lists (`lean/End.lean`, 22 November 2026).** The right end of the tape comes in
four cases. F on blank (`end_F_blank`) gives a crossing turn with an empty near part. E on blank, or F on the last 1
(`end_E_blank`, `end_F_one`), gives an ordinary turn with one more `a`. E on the last 1 is itself a right turn that
bounces like `Turn`. With these, every right turn of the run is one of three list states: `T` (`Turn`), `T2`
(`Turn2`), or `EO` (E on the last 1). `astep` computes the next state on lists alone, by running XORs and the
stopping rule of the right sweep. It returns `none` in only two cases:

1. F reaches the blank end during a crossing, while the far part is not used up;
2. an even crossing bounce is blocked by its far part (impossible when the far part is clean, `far_even`).

Proved in Lean:

* `astep_sim`: each list step is at least one step of the machine.
* `start`: the first right turn, step 12, is `EO [b, a]` with prefix 1.
* `not_halts_of_arun`: if `arun k (EO [b, a] none true)` is defined for every `k`, the machine never halts from blank
  tape.

So the whole holdout is now one question about one list program: does it ever reach case 1 or case 2? The Python
version (`py/listmachine.py`) agrees with the real machine at every one of the 17,758 right turns of the first
2·10^8 steps. Evaluating the Lean `arun` with `#eval` gives the same tapes as the Python version after 300 and 2,000
list steps, and neither case occurs in that run.

**40,000 list steps (`py/listmachine.py run 40000`, about 25 minutes).** Run on its own from `start`, the list machine
takes 40,000 steps without reaching case 1 or case 2: 17,897 `T` turns, 22,084 `T2` turns and 19 `EO` turns. The far
part is clean (`dbl (true :: ws)`) at every one of the `T2` turns, and the zone grows to 21,395 letters.

**Odd runs stop the sweep (`lean/Race.lean`).** A right sweep from F stops at the first 0 it reads in E, so it reads
a whole word without stopping and ends in F only if the word is in `(0 | 11)*`. Call a 0 followed by an odd run of 1s,
followed in turn by a 0 or by the end of the word, a *witness*. Proved in Lean:

* `rswL_witness`: a sweep never gets through a word with a witness and ends in F.
* `astep_T2_witness`: a crossing turn whose far part is clean and whose frozen word `s` has a witness always has a
  next list state. That covers both failure cases at once.

So case 1 needs a crossing turn with blank end whose frozen word has no witness. In the 40,000 list steps
(`py/race.py 40000`) there are 18,062 crossing turns with blank end, and 18,052 of them have a witness. The other 10
come right after the 7 times that E reads the last 1 during a crossing. Six of those times, `s` is `0` (and once then
empty) for one or two bounces. Once, after list step 28,414, it lacks a witness for bounces 1, 3, 4 and 5 (`s` is
`0`, `10`, `0110011110000110`, `110011110000110`). The list machine gets past all of them, but only because of the
near part. What is left for case 1 is to show that those first few bounces after E reads the last 1 are safe, and
that the witnesses never run out after that.

**The ten turns without a witness, as theorems (`lean/Window.lean`, 22 November 2026).** The ten come in six
*windows*: the first bounces after E reads the last 1 during a crossing (an `EO` turn with a far part, which erases the
last 1, so the end is blank from then on). The near part at those six `EO` turns is one of three words:

| near part at the `EO` turn | windows | turns without a witness | Lean |
|---|---:|---:|---|
| `b a b a^6` | 4 | 4 (bounce 1, `s = 0`) | `window_W3`: within 2 list steps |
| `b a b a^12` | 1 | 2 (bounces 1, 2; `s = 0`, empty) | `window_W6`: within 3 list steps |
| 43 letters, list step 28,450 | 1 | 4 (bounces 1, 3, 4, 5) | `window_W43`: within 6 list steps, far part starting `u v v` |

Each theorem is about a family of list states, not just the run's: it holds for every prefix `p` and every clean far
part (`dbl (true :: ws)`, for any `ws`; for the third, any `ws` starting `0 0`). It says that `astep` does not fail
for that many steps and reaches a `Safe` state: the crossing is over (`Plain`, what a bounce with no lone 1 returns),
or the frozen word has a witness and the far part is clean (`Witnessed`; then the next step exists, `witnessed_step`,
which extends `astep_T2_witness` to far parts with leading `a`s). The proofs keep the far part symbolic: the near
side reads only the run of `a`s it absorbs after an odd bounce (`coreO_falses`, `core_odd`), and an even bounce turns
the far part's 4-cell word into its running XOR (`core_even`, from `far_even`). The 43-letter window is written by
`py/window43.py`, one lemma per bounce.

**What this does not do, and why.** It does not close the holdout: it covers the turns where witnesses are missing,
not the claim that witnesses never run out later in a crossing, and it takes the `EO` near parts and far-part prefixes
from the run. Both of those depend on the far part, which is the zone the growing phase built:

* `eo_W1_fails`: `EO (b a b a^2)` fails at once, for every clean far part. The run's `b a b a^6` is `b a b` plus the
  `2 + 2z` letters `a` absorbed from the far part's first run `u v^z`, with `z = 2`; a far part starting `u u` gives
  `b a b a^2`.
* `py/game.py` plays the near side against a free far part (the run lengths `z` it hands over are chosen freely). It
  finds failures from crossing starts `a^m` (m = 1, 2, 3, as in the run) and from real states of the run two bounces
  after an `EO` turn: a long run of `a`s turns the near part into a zone that eats the whole frozen word two letters per
  bounce, like a growing phase.

So the near part cannot be handled on its own; a proof has to say which run lengths the far parts of real crossings
have, which is the Lucas-theorem structure of the zone at the end of a growing phase.

**A faster list machine (`c/listmachine.cpp`).** The same list machine in C++ (it matches `py/listmachine.py` state for
state on the first 3,000 steps; its step count also counts the turns handed back by the right end, so it runs a little
ahead of the Python count). `./listmachine 1000000` (about 25 minutes) runs 10^6 list steps without a failure: 458,336 `T`,
541,637 `T2` and 27 `EO` turns, and the zone grows to 620,913 letters (about 1.2 million cells; with the left end
growing like twice the square root of the step count, that is of the order of 10^11 machine steps, an estimate, not a
count). E reads the last 1 during a crossing 8 times, always with one of the three near parts above (`b a b a^6` six
times, `b a b a^12` and the 43-letter word once each), and the 12 crossing turns with blank end that have no witness
are all in those windows.

**Do witnesses run out? Perturbed orbits (22 November 2026, `c/locality.cpp`, `c/perturb.cpp`).** The Lean windows
cover every crossing the real orbit makes in 10^6 list steps, but they do not show that witnesses never run out later.
Three experiments say why a proof along these lines is hard, and suggest the machine may well halt in the end.

- *Locality (observed).* The next crossing start (its near part `a^m` and the first 30 letters of its far part)
  depends only on the last 200 or so letters of the frozen word. `./locality 12240 200 12 7` keeps the last 200
  letters, randomizes the rest, the length, the zone and the prefix, and all 13 runs print the same next crossing;
  with only the last 30 kept (`./locality 12240 30 20 0`) they differ. So the far parts the growing phase builds are
  a function of a short, deep window of the previous frozen word, with carry-like dependence on its far end, and
  there is no evident finite description of them.
- *A random far part fails.* Run against random clean far parts, the near side (`py/game.py`) fails in about 3% of
  crossings, almost always within about 30 bounces. The real orbit's far parts are not random, but nothing found so
  far separates them from the failing ones.
- *Perturbed orbits halt.* `./perturb 186 10 1000 9 11 1000000000` runs the list machine from blank tape to list
  step 186, keeps the last 10 letters of the frozen word, randomizes the rest and the prefix, and follows 1000 such
  orbits through 9 more crossings. At each `astep` failure it rebuilds the tape (`cfg` of End.lean) and runs the
  real machine for up to 10^9 steps. Per crossing after the cut, the failures (and real halts among them) are
  0, 5 (2), 0, 23 (23), 4 (4), 10 (4), 10 (8), 11 (4), 4 (2), 0: 67 failures, 47 of them real halts, out of 1000
  orbits. That is about 0.5 to 1% of orbits halting per crossing. Later the rate seems lower: from list step 12240
  (K = 10, 120 orbits, 4 crossings) there was 1 failure in 476 crossings (halting not checked), and with K = 200
  none.
- *The real orbit and its siblings.* The unperturbed orbit runs 10^6 list steps without failure, and so do three
  other small starts of the list machine (`EO` with `W = 101000`, `p = 0` and `p = 1`, and `W = 1010`, `p = 1`):
  10^6 list steps each, no failure.

So the machine behaves like a Collatz-like probabilistic halter: each crossing is a fresh, nearly independent trial
with a small (and perhaps falling) chance of halting, and orbits that the machine could have taken do halt. A
non-halting proof would need hidden structure that makes the real far parts special, such as a closed description of
the words the growing phase builds; none has been found. A halting proof would need to follow the real orbit to the
failing crossing, which at the present growth (epoch step counts about 3 times larger each time) may be far beyond
reach. A bit-parallel list machine would push the halt hunt further.

**The halt hunt on the real orbit (23 November to 9 December 2026, `c/bitlist.cpp`).** A bit-parallel list machine
(64 letters per machine word, one fused pass per bounce, threads for long zones) matches `c/listmachine.cpp` state for
state on the first 150,000 steps and reproduces its 10^6-step counts exactly, about 20 to 50 times faster. From blank
tape it ran 4.005·10^8 list steps without a failure of `astep` (about two weeks on 3 cores, resumed from checkpoints
after many container restarts): 221,783,554 `T`, 178,716,405 `T2` and 41 `EO` turns at list step 400,500,000, the
zone reaching 3.0·10^8 letters (about 6·10^8 cells). E reads the last 1 at list steps growing by a factor of about
1.75 (4,463,710, 7,833,642, 13,742,098, 24,102,211, 42,285,079, 74,185,719, 130,131,762, 228,305,441, 400,578,377),
each followed by one long crossing (the one after 1.30·10^8 ran to about 1.74·10^8, the one after 2.28·10^8 to about
3.05·10^8), but the last time E read it during a crossing was at list step 471,169, and after the first 10^6 steps
there was no crossing turn with blank end at all (192,818 in all, 12 without a witness, all early). So the hazard that
makes perturbed orbits halt has not come back on the real orbit. At the events at 228,305,441 and 400,578,377 the
frozen word had shrunk steadily (about 2.15 letters per list step) and ran out right at the event, which is the case
the next paragraph calls safe. On a failure the program saves the state, and `./bitlist tm H state` rebuilds the tape
and runs the machine. The next E event is expected near list step 7·10^8.

**Block jumps and the other starts (21–22 December 2026).** `c/jump.cpp` in
[1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF](../1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/README.md) runs this list
machine exactly but about 1,000 times faster: away from the head the zone evolves by `U -> b/(1+y) + yU/(1+y)` over
GF(2), so thousands of bounces are jumped at once (details there). Its state at list step 617,843,339 of this orbit is
byte-identical to the `c/bitlist.cpp` checkpoint at that step. With it this orbit has run 2,134,386,343 list steps (45
E events) without a failure, and the mirror's start D orbit 2,888,060,586 (48 E events), including a crossing of
1.47·10^9 letters whose near end was blank on all of its roughly 6.6·10^8 turns, the only place the failure "F reaches
blank end inside a crossing" can occur (long-run jobs `...-pascal-jump-A`, `...-pascal-jump-D`, paused on 22 December
only because their checkpoints reached the storage cap). But the start E orbit (`EO [b,a,b,a,a,a]`, p = 1) **fails** at list step 245,194,932 and
1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF halts: the lemma "the list machine never fails" is false for one start, so
the perturbed hazard above is a real possibility here too.

**The near end runs on its own (23 December 2026, `c/nearend.cpp`).** The list of 1.5·10^9 letters has a short
description after all, but it is not a description of the bulk. Call an *epoch end* a list state whose frozen word is
empty: E on the last 1 with no far part, or a crossing that starts without that event.

* *The bulk is a recording that is never read back in the same epoch.* Store the zone far end first, `U` its odd
  class (the 4-cell word) and `E` its even class. A plain bounce is `U'[q] = 1 ^ par(E) ^ XOR_{i >= q} U[i]` and
  `E'[q] = XOR_{i < q} E[i]`: when the even class is zero away from the head, the letters near the head depend only on
  letters nearer still. After `J` plain bounces the far `J` letters are the subset-sum (Sierpinski) transform of the
  bounce parities, `U[q] = XOR_{e subset of q} b_{J-1-e}` with `b_j` = 1 xor the zone's parity at bounce `j`
  (checked on the epoch ending at list step 153,048: every `q < 3,000` and 1,200 sampled `q` up to `J` = 36,304
  agree, and half of 800 sampled `q` beyond, as for unrelated bits). The transform is a bijection, and `U` and its
  transform are both incompressible (xz 1.00 at 3·10^5 and 5·10^5 letters, half ones). So the bulk has no shorter
  description than itself, and storing only the odd class (half the bits; at every epoch end checked the even class
  is zero beyond the 20 letters nearest the head) is the best a checkpoint of the bulk can do.
* *Defects are short-lived.* A letter of the even class is born at the head, moves two letters per bounce while the
  zone grows three, and makes the right sweep stop on it, which cuts the zone there. In 36,242 plain turns of two
  epochs the lowest such letter was within 4 letters of the head 89% of the time, within 16 letters 98.8%, and never
  deeper than 39 (roughly halving every 3 to 4 letters).
* *A crossing reads the zone from the near end outwards.* An even bounce replaces the far part by its running XOR
  taken from the near end, so the far part's letters down to depth `d` always depend only on the starting zone down
  to depth `d` (exact). What the crossing writes first, from the near end of the old zone, is the bottom of the
  frozen word, which the growing phase reads last.

Together: the nearest `K` letters of the zone at an epoch end are a function of the nearest letters at the epoch end
before, as soon as the defects left over from the far part have died out. The first two steps of that argument are
exact; the dying out is observed. `c/nearend.cpp` runs this *near-end orbit*: the exact list machine until the zone
has `Kmax` letters, then epoch after epoch keeping only the nearest (at most `Kmax`) letters, with a random clean word
of a few thousand letters as far part. Each epoch is run for several far parts and both prefixes; they must give the
same events and agree on the next start (they agree on about 1.7 `K` letters, of which `Kmax` are kept). An epoch
costs a few milliseconds whatever the real zone's size.

| start | machine | recorded E events reproduced | what the near-end orbit does next |
|---|---|---|---|
| A | this machine | 46 of 46 (to list step 1,233,086,260; 31 of them after the exact start-up) | from the event at list step 1,233,086,260 on, the start of every epoch equals the start 17 epoch ends later on its nearest 2,250 letters; the depth of the repetition grows from epoch to epoch (below); no failure in 3,000 epochs |
| C | 1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA--- | (not compared) | the same 17 words in the same order (compared on their nearest 96 letters), from the 9th epoch end after its list step 5,118 |
| D | 1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB | 49 of 49 (to list step 1,954,156,993; 34 after the start-up) | 24 more epoch ends, then the list program stops ("F reaches the blank end inside a crossing", zone about 10^13.9 letters); the real table run from that tape is a list state again 17 letters later; 22 epoch ends after that it stops for good (below), zone about 10^18.3 letters |
| E | 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF | the known failure | stops at the fifth bounce of the epoch at 10^8.2 letters with "even bounce blocked by the far part": the exact run's failure at list step 245,194,932 (zone 184,168,219 letters), from the same 96 nearest letters |
| `ba`, 0 | 1RB1RA_1RC0RF_0RD---_1LE1LF_1LF1LE_1RA0LD (the table from state F; known to halt at step 17,825,053) | the known failure at list state 5,127 | stops with "even bounce blocked by the far part" and halts, 5 cells left of the right end |
| `baba`, 0 | the list start of 1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD (slow twin table, observed) | (not compared) | period 17 from the 18th epoch end after list step 4,473; no failure in 3,000 epochs |

`python3 py/nearend_check.py ./nearend A data/jump-events-A.txt` (and `D`, `data/jump-events-D.txt`) does the
comparison with the events the exact jump runs recorded. The outcomes are the same for `Kmax` = 1,000, 2,500, 5,000
and 8,000, 3 to 8 far parts and other seeds; with `Kmax` = 600 the far parts stop agreeing and the program says so.

*What stops start E, and will stop start D.* At the fatal epoch end the zone's nearest 17 letters,
`10100010101000101`, carry 7 ones, all in the even class, and the odd class has no 1 nearer than depth 27. The first
bounce finds no place to stop, the whole zone becomes the far part with its near end one letter out of step, three odd
bounces eat three of its `b`s and the first even bounce is blocked. Run with the real table from that list state,
every far part tried (6 lengths, both prefixes) halts in state B on a 1, 21 cells left of the right end, after 18
steps per cell of tape: the exact run of start E did the same (6,630,055,723 steps on 3.7·10^8 cells). Start D
reaches this same epoch end (the same nearest 2,500 letters) 81 epoch ends after its list step 4,577: its near end
has joined start E's.

*What this is.* Not a proof. For start A it is a computed prediction that the list program never fails and the
machine never halts, with a finite object behind it: 17 words of a few thousand letters that the epoch map permutes.
For start D it is a prediction that the machine halts when its zone has about 2·10^18 letters, of the order of
10^37 steps, out of reach of any run (the paused exact runs are at 1.5·10^9 letters). Both rest on one unproved
statement: at the end of a growing phase the zone is clean except for letters the near-end orbit sees. The "perturbed
orbits halt" paragraph above is consistent with this: a perturbation changes the near end, and then the orbit is a
different one. A proof for start A would need that statement for the far parts the machine really builds; proving it
for every clean far part is not possible as stated, since a far part can be chosen to leave a deep defect.

**A prediction ahead of the exact run, confirmed (23 December 2026).** The block-jump run stopped at list step
2,134,386,343 inside an epoch. The near-end orbit said that its next event (E reads the last 1) comes with no crossing
in between, at a zone of about 1.6·10^9 letters of even length, with the 96 nearest letters

    101000101010001000001010101010101000101010101010000010101010100010001000101010000000000000001010

This was written to `/mnt/project-files/notes/pascal-near-end/prediction-start-A.txt` before the exact run was
continued from the paused checkpoint (longrun job `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF-pascal-next-event`, 70
minutes). The exact run: at list step 2,163,447,882 E reads the last 1, no crossing since the checkpoint, zone
1,625,003,842 letters (even), and the 96 nearest letters are the predicted ones, all 96. This is the 47th event of the
exact run and the first one predicted before it was computed. For start D the next exact event (predicted: near end
`1010000000010001`, odd zone length, after the crossing with a blank end) needs about 5.4·10^8 more list steps and a
checkpoint above the storage cap, and has not been run.

    g++ -O2 -fopenmp -o nearend c/nearend.cpp
    START=A ./nearend orbit 3000 2500 1500 4        # about 2 minutes; START=C, D, E likewise
    python3 py/nearend_check.py ./nearend A data/jump-events-A.txt
    START=A ./nearend walls 153100                  # the bounce rule and the wall rule, 20 seconds

**Why the prediction is not a proof: walls (23 December 2026, `./nearend walls`).** An attempt to turn the period-17
prediction into a proof of non-halting. It gives an exact rule for the "defects" above, a precise statement that
implies non-halting, and the reason that statement is out of reach of a proof: it is a statement about coin flips.

*The bounce rule (exact; checked on all 84,772 plain turns of the first 153,100 list steps).* Store the zone far end
first, `Z[0..n-1]`, and continue it by the differences of the frozen word: `Zv = Z` followed by `x[k] + x[k+1]` for
`x = 1, s`. A bounce of the growing phase is

    Z'[0] = 0,   Z'[1] = 1 + par(Z),   Z'[j+2] = Z'[j] + Zv[j]   (mod 2),

cut after the first 1 that would be followed by another 1 (the rest of the line stays frozen). So the two classes of
positions evolve separately, each by a running XOR, and they meet only in the rule "no two 1s side by side". This is
the Pascal row of `lean/Pascal.lean` with the place where it stops.

*The wall rule (exact; checked on all 20,209 turns with a wall, and on 10,395 turns of start D).* Call a 1 at an even
far-first position a *wall*: it is where the zone's 1s change class. Let the deepest wall be `d` letters from the
head. If the nearest `d + 1` letters have even parity, the next zone is cut just behind the wall and the wall is gone
(everything nearer goes back to the frozen word and is read again). If they have odd parity, the wall stays and moves
two positions. Nothing else decides a wall's fate: not the letters beyond it, and not its age.

*Walls die like coin flips.* The parity of the letters nearer than a wall changes from bounce to bounce like a fair
coin: of 8,488 walls in the first 153,100 list steps, 64% live at least 2 bounces, 35% 3, 19% 4, 10% 5, 5.6% 6, 2.8% 7,
1.1% 8, 0.45% 9 and 0.17% 10, one half per bounce, and a wall that lives `t` bounces gets about `3 t` letters deep. The
deepest wall of an epoch therefore grows with the logarithm of the epoch: 27, 34, 46 and 39 letters in the epochs of
2,122, 10,756, 32,666 and 36,303 plain turns. There is no bound that holds for all epochs.

*How far the far part reaches (measured, `DUMP=` and the far parts of `orbit`).* Two runs with the same near end and different far parts do not agree as soon as the last letter that
differs has been read. A wall that dies sends the letters nearer than it back to be read again, the two runs then
cut the same frozen word into bounces at different places (at the same place of the frozen word their zones differ
and their bounce counts differ in parity), and they fall into step again only at one of a few places. For the 12 words of the cycle with even length the next near end is fixed to about 1.74 times the depth kept,
less a margin: over 216 cases (12 words, 18 depths from 1,000 to 4,400 letters, 48 far parts each) the margin has
median 272 letters, exceeds 600 in 10% of the cases and 1,000 in 1.4%, and its largest value is 1,678; the tail falls
by a factor e about every 200 letters. For the 5 words of odd length the next near end is fixed to the same depth as
the one kept, with a margin of 8 to 28 letters. (So one turn of the cycle multiplies the fixed depth by about
1.74^12, or 1.5 per epoch.)

*The statement that would settle the machine.* Claim (C): at every time E reads the last 1 with no far part, from
list step 1,233,086,260 on, the nearest 2,500 letters of the zone are one of the 17 words of the cycle, in their cyclic
order (`data/cycle-words-2500.txt`: parity of the length, then the letters, nearest first), and the zone has no
wall deeper than 2 letters. (In the cycle, 5 of the 17 words have odd length and walls at depths 0 and 2; the other
12 have none.) If (C) holds the list program never fails: the growing phase cannot fail,
and a crossing can fail only in its first bounces or at a far part that is not clean (`lean/Race.lean`,
`lean/Window.lean`), and from the 17 words with a clean far part it does not (computed with random far parts; a Lean
proof of this implication looks like more theorems of the kind of `window_W3` and has not been written).

*Why (C) cannot be proved by a finite check.* (C) passes from one epoch to the next when the far part's reach, the
margin above, stays smaller than the depth to which the zone already follows the cycle, and when no wall born in
the growing phase is alive at its end. Both are chance-like events of the data, with chances that fall
exponentially in the depth: about `e^(-L/200)` for a reach of `L` letters, about `2^(-d/3)` for a wall at depth `d`.
For the part of the zone the near-end orbit keeps the outcome is computed: with 50,000 letters kept, the near end
of each epoch agrees with the near end 17 epochs later on 51 letters at the 11th epoch end after list step 87,365, on
1,253 at the 21st, 3,824 at the 24th (list step 1,233,086,260), 6,260 at the 25th, 10,723, 18,525 and 32,152 at the
26th, 28th and 30th, and on all 45,000 letters compared from the 31st on. So the near end does not join the cycle at
one moment: it has been converging to 17 fixed infinite words from the head outwards since the start, and (C) is
the statement that this goes on. What is left is the same question at every greater depth, each time on new data. The data are the machine's own earlier bounce parities passed through the
Sierpinski transform, with no shorter description known, so the statement has the shape "a given chaotic sequence
never shows a pattern whose chance at depth `L` is `e^(-L/200)`": true by every count, and not accessible to a proof
by any method known for these machines. A worst-case argument is not available either: the fate of a wall is a parity of
the letters nearer than it, which the far part helps to set, and no bound on a wall's life over all far parts is
known; and a different near end is what sends start D and start E to the fatal word.

**The real run at its latest epoch end (23 December 2026, longrun job `...-pascal-epoch-end-check`).** The paused
block-jump state was run on once more to list step 2,163,447,882, where E reads the last 1 with a zone of
1,625,003,842 letters, and this time the whole zone was examined.

* It has no wall: not one 1 at an even far-first position in 1.6·10^9 letters (the word has even length; this is
  the 9th word of `data/cycle-words-2500.txt`).
* Its nearest 50,000 letters are, letter for letter, the 50,000 letters the near-end orbit computes for this epoch
  end when it is given nothing but the nearest 50,000 letters of the zone at list step 87,365 (zone 65,716 letters)
  and random far parts from there on: 25 epochs and a factor 25,000 in zone length earlier. The nearest 60,000 real
  letters are in `data/zone-near-A-list-step-2163447882.txt`.

*What this means.* The machine never halts unless, at some epoch, the far part's reach exceeds the depth to which
the near end is already fixed. With the 60,000 real letters above as the starting point that depth is at least
60,000 letters at every later epoch end (it is multiplied by about 1.5 per epoch), so in the model the chance is of
the order of `e^(-60,000/200)`, below `10^-100`, and almost all of it sits in the next few epochs. It is far below
anything a computation could meet, and it is not zero by any argument at hand: the machine is settled by a count of
chances, not by a proof. The same holds for the predicted halt of start D: it needs the real zone to follow the
near-end orbit for 81 more epochs, up to 2·10^18 letters, and what could prevent that lies in data that cannot be
computed.


**Safe and dangerous epochs (observed, 25 November 2026, `c/bitlist.cpp`).** Each epoch ends when E reads the last 1
with no far part. The whole zone then becomes the far part of the next crossing. Usually the crossing starts at once,
with a 1 at the right end (`r = 1`), and then no crossing turn has a blank end, so no witness is needed. In the first
3·10^6 list steps, the epochs where this did not happen are exactly those whose zone, read from the head at E's event,
starts `101001` (otherwise `101000` or `101010`). In 6 such epochs E turns back first. Three times a second E event
follows at once and the crossing starts safely; three times (list steps 38, 9,201 and 471,164) the crossing starts with
E reading the last 1 again, `r = 0`, and every turn needs a witness. A crossing that ends with `r = 0` passes the
blank end on to the next epoch, which explains the other early dangerous crossings. Nothing in the frozen word seems to
force the safe prefix. With the real frozen word at the end of the crossing at list step 629,196 replaced by random
letters, 13 of 30 runs started the next crossing without E's event at all, and 2 more reached it with the zone starting
`001000`. The real frozen words have stable statistics (44.6% ones and the same run-length distribution at every epoch
from 1,546 to 1.3·10^6 letters), like a random sequence. On the real orbit the 12 epochs after list step 471,169
(17 E events, up to list step 400,578,377) were all safe.

**Where witnesses come from: clean near parts (`lean/Race.lean`, 25 November 2026).** Of the 18,062 crossing turns
with blank end in the 40,000 list steps, 17,878 have a *clean* near part, `dbl (true :: ws) ++ [false]`
(`10 (00 | 10)* 0`) (`py/race.py shapes 40000`). The bounce is then odd exactly when `par false ws` is true. Proved
in Lean:

* `near_odd`: an odd bounce of a clean near part stops inside the near part. The swept part becomes `(10)^j 1`, so with
  the even number of 0s an odd bounce takes from a clean far part, the next near part is clean again. The frozen
  word gets `0 (00 | 11)* 1` put in front of it.
* `near_odd_witness`: that new front ends in `0 1`. So if the old frozen word was empty or started with 0, the new
  one has a witness at its front.
* `near_even`: an even bounce of a clean near part against a frozen word `0 s` eats the 0, leaves `s`, and the next
  near part is `dbl (true :: false :: sx false ws)` plus the 0 the far part gives. That is clean again.

So inside a crossing an odd bounce never removes a witness, and it adds one when the frozen word starts with 0. An
even bounce removes at most the 0 in front. The counts by case (near part, bounce, first letter of `s`):

| near part | bounce | `s` starts with 0 | `s` starts with 1 | `s` empty |
|---|---|---|---|---|
| clean | odd | 8,185 | 1,925 | 1 |
| clean | even | 7,222 | 545 | 0 |
| other | odd | 24 | 87 | 0 |
| other | even | 32 | 41 | 0 |

The cases not covered by these lemmas are the even bounces against a frozen word that starts with 1, where the sweep
goes on into `s` (545 clean, 41 other), and the 184 turns with a near part that is not clean. Those near parts come
from the deep even bounces and go back to clean within a bounce or two. To close case 1, one still has to show that
these sweeps never use up the last witness.

**Crossings as one map (observed, `py/crossing.py`).** A crossing starts when `nxt` is `none`. By then the right
sweep has used up the whole frozen word. What is left is the swept zone `W`, the prefix `p`, and the end cell `r`
(blank, or a single 1), with the head in F or E according to the first letter of `W`. So the whole crossing, up
to the next turn with no lone 1 inside the zone, is a function of `(W, p, r)`. The function `crossing` runs it, and it
matches the real run at all 13 crossings of the first 2·10^7 steps. The machine is therefore an iterated map on
crossing starts: a crossing writes a short zone and a frozen word, then `nxt` runs until the next crossing starts.
It can halt only if some crossing leaves the three shapes.

Write `W` (nearest letter first) as runs of `a` between its `b`s. The 17 crossing starts of the first 2·10^8 steps
(|W| from 19 to 12,192) have these features:

* The last run (at the prefix) is always odd.
* Every inner run is odd except at most two even runs among the first five (lengths 2, 4 or 8). So past the first few
  letters the zone is a clean 4-cell zone.
* The first run is 0, 1, 2 or 3.

The run never breaks a crossing, but these features do not rule a break out:

* In the small-word table (`crossing.py table`: inner runs 1, 3 or 5, up to 5 `b`s), an even last run breaks about a
  third of the time. Odd last runs are safe when the first run is 2 or 3. With first run 0 or 1, 28 words still
  break, for example `(0, 1, 3, 5, 3)` with `r = 1`.
* Allowing inner runs up to 9, 440 of 18,744 cases with first run 2 or 3 and odd last run break, for example
  `(2, 1, 7, 1, 1)` with `r = 0`.

Which zones are safe therefore depends on run lengths modulo higher and higher powers of 2. That is the dyadic
pattern of Lucas' theorem again. A proof would have to show that the zones built by `nxt` from a crossing's output
avoid these words, and no candidate statement for that is known.

A stronger form holds at every right turn in E, on all nine machines of the two tables, for 10^9 steps each
(`c/evenblocks.c`): every block of 1s between the two ends of the tape has odd length, except the block under the head
and at most one "wall" block to its left, and there is no `00` between the ends of the tape. Sampling every step shows the same picture
between turns: no `00`, and the parity of the offsets of the 0s switches at most once on each side of the head. An
abstract interpretation built on that (`py/absz.py`: K cells each side kept exactly, the rest summarized by its first cell,
the parity of its first 0 and the number of parity switches; K = 2 to 8, up to 3 switches) does not close: it lets the
head reach configurations with a second switch near the right end, or with a `00` that the real run only makes
for a moment in D. Closing it needs the letter structure (block lengths mod 4) in the summary.

**The other machines of R05.**

- Same table, other start (`1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`, and the mirrored
  `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` and `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---`): every theorem above is
  about the table, for any surrounding tape, so it holds for them after renaming the states. Lean checks it for
  `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` (`lean/Pascal.lean`, `lean/Lucas.lean` in its folder, written by
  `py/port_pascal.py`); the mirrored two would need the tape sides exchanged. The 2-cell-letter invariant holds at
  every right turn of all three runs for 10^9 steps.
- The slower twin `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` follows this machine step for step up to a break
  (`lean/Twin.lean` there; `lean/Joint.lean` there: one of the two halts exactly when a break comes, so a non-halting
  proof here settles the twin, but a halt here need not: in 60 of 60 perturbed orbits that halt this machine the twin
  runs on, `c/pairfail.cpp` there), so the bounce applies to it through that simulation; the four other holdouts on the twin's
  table are that table started in B, C, E and F. The invariant holds at every right turn in E for 10^9 steps of the
  twin table started in A, B, C and E; started in F (`1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE`) it fails at 12 right
  turns near step 2.6·10^7, each within 30 cells of the right end. The twin halts only on `F> 0 0 1 1`, so a failure
  is not a halt there.
- `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB` runs rule 102, whose `j`-th power is `v[i] = XOR_k C(j, k) w[i + k]`,
  odd exactly when the binary digits of `k` are among those of `j` (the same theorem of Lucas); its danger pattern is
  a gap of words reaching all `y` under that map. Done there (`lean/Xor.lean`, `lean/XorLucas.lean`): the round trip
  is proved to be rule 102 for every length, with the same Lucas lemmas, and a gap can reach all `y` only if it is
  already a row of Pascal's triangle mod 2.

## Notes for later

- The turning places and the left end are now rules on blocks; the missing piece is the format of the tape at the
  start of an epoch (which blocks the crossing phase can leave) and what the right end does with it.
- The three other machines with this table (see Related machines) obey the same block rules after renaming states
  and mirroring; their runs are different.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 12 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

- Run lengths mod 4 with memory beyond the window (21 November 2026, `py/rlcps.py`): each side is its K nearest runs
  (1-runs exact up to T, longer ones by length mod 4; 0-runs exact) plus an n-gram summary of the runs beyond, grown
  to a fixed point as in n-gram CPS. K = 2..6, T = 4..8, n = 2..4: every closing parameter set reaches a halt in the
  abstraction, the others exceed 2·10^6 configurations. The spurious paths all go the same way: F walks right far past
  the window, and the summary it built on earlier walks offers block sequences that never occur in the frozen tape
  (even blocks, `0 0`). The summary does not know that the tape right of the zone is a word in `11` and `01`.
- A fixed feature automaton read from the far end of each side (`py/dfactl.py`: open run and its length mod 4, the
  number of even blocks and of `0 0` gaps seen, capped): halts in the abstraction after about 2,200 abstract
  configurations, through a `0 0` created at the right end early in the run and carried to the head. Counting
  features cannot tell "a `0 0` at the right end" from "a `0 0` in the bulk".

What a proof needs instead is the phase structure: the growing phase is now in Lean for clean and walled zones
(`lean/Absorb.lean`), and in the crossing phase the run looks like the wall of `absorb3` moving left through the old
zone one block per few bounces (block lists at turns, steps 7,484 to 7,800 above). Writing the wall's step as a block
rule, and the right end's two events per epoch, would give a macro-machine whose states are these phases.

## No halt in the first 10^15 steps, in Lean (27 December 2026)

The list program (`lean/End.lean`) makes one bounce at a time, and a bounce costs a sweep over the zone.  `lean/Far.lean`
is a program for the same states that makes many bounces at once.  The zone, the far part of a crossing and the frozen
word are kept as numbers, one bit a letter.

- **Plain bounces** (`lean/Turns.lean`, `Swp.lean`, `JumpT.lean`, `FoldT.lean`).  Two zones that agree near the head and
  differ, further away, by a multiple of (1 + z^2)^J take the same J bounces: the difference is divided by (1 + z^2)^J
  and shifted along.  With J = 2^k this polynomial is 1 + z^(2^(k+1)), so the far part can be folded to a few hundred
  letters modulo that polynomial, the J bounces made on the short zone, and the long zone put back with one shift and
  one exact division.
- **Crossing bounces** (`lean/JumpX.lean`).  An even bounce divides the far part by 1 + z^2 and an odd one takes off its
  first letters.  Both act from the near end, so the bounces are decided by the first 6 * 2^k letters, and the rest
  follows by one division by a power of 1 + z^2.
- **Levels.**  The short runs use the same jumps with smaller k.  With k = 14, 11, 8, 6 the program needs about 20
  microseconds a list step, whatever the length of the zone.

`runT_ok` and `runX_ok` prove these jumps for every state, with a lower bound for the machine steps they stand for
(four a letter and bounce); `nstep_ok` proves the exact step used where no jump applies, `far_steps` the whole run.
Where a needed form fails (a far part with a 1 at an odd place, for example) the program stops instead of guessing.  It
never did.

`lean/LongRun.lean` (in `check.sh`, half a minute) gives 10^12 steps and `lean/LongRun15.lean` 10^15, both by
`native_decide`.  This is a bound and not a decision: the unproved C runs above go further, to 2.1*10^9 list steps.
The other seven open machines with this list program get the same bound from the same files, copied for their tables at check
time:

```sh
python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py        # 10^12 steps, all eight machines
python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py long   # 10^15 steps, 15 to 25 minutes each
```

## Pages

- [`pages/holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/explainer.html`](../../pages/holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/explainer.html)
- [`pages/holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/proof-status.html`](../../pages/holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**[`1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF`](../1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/README.md) is a slowed-down copy of this machine (observed, not proved).** Read that machine's states A as A, B as B, D as C, E as E, F as F of this machine. Then 4,995,966 of its first 10^7 configurations (tape, head position and state) are configurations of this machine, in the same order. The last one is step 9,999,982 there and step 6,664,008 here, so it takes about 1.5 times as many steps. The tables are not renamings of each other. Lean proves (`lean/Twin.lean` in the other machine's folder, `sim_or_break`, `not_halts_of_noBreak`) that each step of the faster machine is matched by one or three steps of the slower one up to the first break, a configuration where the paired states act differently, and that neither machine halts if no break ever comes. A halt of either machine is itself a break, and the halting transitions of the two do not correspond, so the two are not known to halt together.

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`](../1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB/README.md): rename A→D, B→E, C→F, D→A, E→B, F→C and exchange left and right; it is this table started in state D, in a mirror
- [`1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`](../1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/README.md): rename A→C, B→D, C→E, D→F, E→A, F→B; it is this table started in state E
- [`1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---`](../1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---/README.md): rename A→E, B→F, C→A, D→B, E→C, F→D and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->
