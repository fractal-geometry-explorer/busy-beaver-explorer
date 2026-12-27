# 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE

bbchallenge id 18358. One of the six-state holdouts whose halting from blank tape is open (group G11, family **sweeping bouncer over 0110/1110, with a counter**). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 1RC | 0RB |
| C | 1RD | 1RF |
| D | 1LE | 0LD |
| E | 1RB | 1LA |
| F | --- | 0RE |

## Status

Open. Lean (kernel): the halting configurations and bounded runs (`lean/Blank.lean`); the halt from `C> 1 0` and four shift rules (`lean/Rules.lean`); 60 event rules for all sizes (`lean/Events.lean`). C: no halt in 20,000,000,000 steps. A reduced model of the whole run (measured, not proved): no halt in 8,900 rounds, more than 10^2,680 steps.

## What it does

**Events (new).** An *event* is the head in state E on cell 135 (cells from the start cell; the busiest state-cell
pair of steps 2.5·10^9-3·10^9: 193,833 visits; the visited tape is then cells -107..103,275, so this cell is in the
irregular part near the left end). The most frequent events are 8-step ones (`E> 0 1 0 0 0 1` -> `E> 1 1 0 1 1 1`,
`E> 0 1 0 0 1 1^a` -> `E> 1 1 0 0 0 1^a`) and ones that rewrite a run of `1110` words on the left into `1101`
(`1 0 0 1 1 0 (1110)^(a+1) 1 E> 1 1 0 0 1 1^b` -> `1 1 0 1 1 0 1 (1101)^a 1 1 0 1 E> 0 1 0 0 0 1^b`, 8a+28 steps).
60 rules mined from the run (`py/mined.txt`) are proved in Lean for every value of their repeat counts.
**Coverage** (3·10^9 steps): 2,088,696 events, 6,155 unmatched (99.7%). The events are only a small part of the
run: most steps are the sweeps over the long run (the uncovered events contain them). `C> 1 0` never occurs in that
run (`evcov ... 'C:10'`).

A bouncer with a counter: the head sweeps the whole tape; almost all of it is a run of `0110` (just after a left
turn) or `1110` (just after a right turn), each sweep turning one into the other; a short irregular part at the left
end acts as a counter. Width ~ t^0.66 (57,266 cells at 10^9 steps); turns at the ends at steps 21,462,671 (width
5,066), 31,783,946 (6,687), 54,729,845 (9,924), 84,392,656 (13,141), 156,386,041 (19,614), 252,596,376 (26,091).

Halting: F (on 0) follows only C on a 1, so the machine halts exactly from `C> 1 0` (Lean `halt_ctx`). In 10^9
steps C never read `1 0` ahead (`ctxcount M 1e9 C 3`).

## The game behind the sweeps (25 December 2026)

Measured on runs, not proved. The other two holdouts with this table,
[`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`](../1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/README.md) and
[`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`](../1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/README.md), had already
been decoded to a binary counter playing against base-3 counters; this machine plays the same kind of game with its
own numbers.

**Cut the tape between cells 9 and 10.** From step 150,000 on, the head always comes back over the cut in state D,
and the left half always sends it out again in state B or E. The left half is a clock (a binary counter): after a
first stretch of 245 E it sends, in round j = 0, 1, 2, ...,

    B, N_j times, then E, 3 N_j times,     N_j = 256 * 2^j.

**The right half** is a row of 4-cell words. After every round of rounds 0 to 45 it reads

    0011^31   0110 d d d d   1100^n        d in {0110, 0010, 1110}

- `0011^31` is a counter of 31 base-3 digits (`0011`, `0001`, `0111` = 0, 1, 2, lowest first). Each B adds 1; a carry
  out of the last digit goes on to the right as a B. Under E a block of zeros is crossed, and a block with other
  digits is wiped within a few signals per digit, sometimes with a few B going on to the right.
- `d d d d` is a small base-3 counter: each E that crosses the block moves it one step, and after 81 of them n has
  grown by 2.
- K carries out of the block, once they have brought the words after it to `0110^5 1100^n`, write the number 2K in
  base 3 into the long run (two cells to the right of the word grid). The E stretch wipes that too.

So the only thing that changes from round to round is which base-3 digits 256 * 2^j has.

**What happens** (`c/game.cpp`, which plays a round at a time):

| rounds | right half after the round |
|---|---|
| 0 to 45 | the form above; n doubles |
| 46, 47 | the first carries leave the block (N exceeds 3^31 from round 42 on). Three words `1101 1100 0100` stay in the long run, move right by one word at a time and reach its end a few thousand signals before the round is over |
| from 47 | `0011^31 0110 d d d d 1100^R 1101 e ... e 1011 0011^n` with e in {`1001`, `1000`, `1011`}: the old run has become a **second block** of fixed length R, about 2^50.25 = 1.33 * 10^15 words, followed by a new small counter and a new growing run |
| 109, 240 | the new small counter goes from 4 digits to 3 and then to 2 (the period under E goes 6,561, 2,187, 729) |
| 240 to 8,899 | no further change of form, and **no halt** |

Round 8,899 is beyond 10^2,680 machine steps.

**Why this decides nothing.** The same game with another block length or another first N does halt in some cases:
with a block of 16 digits and N_j = 1000 * 2^j it halts in round 15 (`./game M 60 0 16 1000`), others leave the
regular form. So survival depends on the digits met on the way, and no argument from the shape alone can work. Here
the stable form should last until the base-3 digits of 2^j fill the second block, near round 2 * 10^15; then the
words after it are hit by B again, and a third block may form. That collision has not been computed.

**Checks.** `c/direct.cpp` runs the machine itself: over 2.4 * 10^10 steps the clock is as stated, and the right half
after each of the rounds 0 to 10 is word for word the one of `c/game.cpp`. The left half alone, always entered in
state D, keeps the rule for 2 * 10^8 signals (N up to 33,554,432). The rule for K carries was compared with K single
signals for 200 random cases with K up to 1,500. The skipping of whole periods is
not proved.

**The clock is proved in Lean for every round** ([`tools/trio/lean/Clock.lean`](../../tools/trio/lean/Clock.lean), `round`), with
the cut nine cells further left, before cell 1. There the left half is a plain binary counter, and it sends the head out
3 * 2^k times in state C, then 3 * 2^k times in state B, then the same with k + 1, whatever the right half is, as long as each
visit comes back in D or A. It takes 120 * 2^k - 56 steps of its own for that. The machine reaches the start of round
k = 1 after 289 steps (so there is no irregular start at this cut) and halts exactly if it halts from there. The 256 * 2^j
and 768 * 2^j signals above are the same clock seen nine cells further right; that form is measured.

```sh
cd holdouts/1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE/c
g++ -O2 -o game game.cpp && g++ -O2 -o direct direct.cpp
./game 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE 600          # every round, 2 seconds
./game 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE 8900 0       # changes of the period only, about 75 seconds
./direct 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE 2.4e10     # the machine itself, about 2 minutes
```

## Files

- `py/events.py` writes `lean/Events.lean` (`python3 py/events.py lean > lean/Events.lean`) and `c/rules.txt` (`python3 py/events.py cov > c/rules.txt`); `py/mined.txt`, `py/hand.py`.
- `c/game.cpp`: the reduced game, a round at a time; `c/direct.cpp`: the same quantities read off the machine itself.
- Coverage: the batch's `c/evcov.c` in `../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/`: `./evcov 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE 3000000000 135 E c/rules.txt 0 0 'C:10'`.
- `lean/rules.py` writes `lean/Rules.lean` (halting context and shift rules, by `bbtools.symtm`).
- Near-miss counts: `c/ctxcount.c` in `../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c`.

## Next steps

The clock and the counting of a full block of any length are proved (`tools/trio/lean`). What remains is the right half
alone: show that it answers every visit of the clock's schedule. The missing rules are how the second kind of visit
wipes a partly filled block, and what every later filling leaves behind.


`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: B with 0 under the head, 1 right, 0 two right.

## One simulator for the three machines with this table (25 December 2026)

[`tools/trio/`](../../tools/trio/README.md) runs this machine and the other two holdouts with the same table with one
program that keeps the whole tape and the exact number of steps. **No halt up to counter width 3,962, 10^2,383 steps**
(measured, not proved).
The forms it goes through are those of the reduced game (`c/game.cpp`): a second block of 1,334,399,889,591,204 words from width 54, and a shorter small counter from widths 116 and 247 (round j is width j + 7). By the exact step counts, round 8,899 of the game is near 10^5,360 steps.
Its tapes and step counts were compared with the machine itself, on this run and on 6,200 random tapes, 2,485 of which halt.

### When the long block fills up (25 December 2026)

The long block (1,334,399,889,591,204 words) fills up near counter width 2.11·10^15, far beyond any run. A Lean proof shows that a full block of
any length acts on the tape behind it like a short one ([`FullBlock.lean`](../../tools/trio/lean/FullBlock.lean)), so the
filling was computed on short blocks whose power of 3 compares with a power of 2 in nearly the same way: all 729 states of the
small counters with a block of 93 words, and 66 random variants. **None halts.** The full block stays, and a new, far longer
block starts behind it with a new small counter, which is the old form one level up. Not a proof for the real tape.

**Other fillings can halt** (corrected on 25 December 2026). With other leading digits, 1 of 657 made-up fillings of
`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` halts, and 0 of 201 and 0 of 150 of the other two machines. Every later filling has
new leading digits, so each may be another chance to halt. Details: [`tools/trio/`](../../tools/trio/README.md#when-the-long-block-fills-up).

### The machine is a map on layers of digit blocks, in Lean (27 December 2026)

The right half starts with the word `011`. It turns the clock's visits into `E^(2^k)` and then `C^(3·2^k)` for the tape behind
it, and at width 1 that tape is already a list of layers of base-3 digit blocks (`(011)^2 (0011)^5`), the layered map found for
`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`. **The machine never halts if this explicit map, started at width 1, answers every width**
(`machine1_of_layers` in [`Uni.lean`](../../tools/trio/lean/Uni.lean), checked by the kernel, nothing compiled). Run in Python
(`tools/trio/layers.py --machine 1`), the map reproduces what `trio.cpp` saw on the whole tape:
a block of 31 digits, a counter of 4 digits, the long block of 1,334,399,889,591,203 digits from width 54, and a small counter that shortens at widths 116 and 247. From width 117 on, every run of looks either meets a zero block, wipes its block, or is 5 looks on a
counter of at most 3 digits, which can only shorten it. On paper this goes on until the long block fills near width
2.11·10^15; what happens there is the open part.

### No halt before the long block fills, in Lean (27 December 2026)

**The machine reaches width 2,114,973,785,529,663 with its long block of 1,334,399,889,591,203 digits, so it does not halt in the first
2^2,114,973,785,529,663 steps** (`machine1_reaches`, `machine1_runs` in [`Bound.lean`](../../tools/trio/lean/Bound.lean), checked by the kernel, nothing compiled).
In every width the blocks in front are wiped clean, and the counter at the far end, once it has at most three digits, can only get shorter.

What the filling does stays open. On shortened tapes with nearly the real leading digits, none of 200 halts (126 come back to the old form
one level up within 700 widths, the rest not yet). But fillings of other lengths can halt (length 230, the same in two programs), and the leading digits alone do not decide the
outcome; it depends on low digits of 2^k that are not known. Details:
[`tools/trio/`](../../tools/trio/README.md#the-filling-again-with-a-model-of-the-joints-27-december-2026).

**No unknown number was found that halts it at the filling.** With the real leading digits, only the count of looks modulo 54 is unknown in each width. `tools/trio/values.py` tried every
remainder, from 6 widths before the filling to 7 after: 67,716 tapes, no halt. In 810 of them a short block forms behind the full one. Run exactly, on 63 shortened tapes with nearly the real leading digits `trio.cpp` saw 6 short blocks; 5 filled again and the tape went back to its usual form, 1 ran out of time, and none halted. So
the question stays open, but the short blocks look harmless there. This is a search on a model, not a proof. Details:
[`tools/trio/`](../../tools/trio/README.md#which-numbers-would-make-a-filling-halt-27-december-2026).

## Pages

- [`pages/holdouts/1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE/explainer.html`](../../pages/holdouts/1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE/explainer.html)
- [`pages/holdouts/1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE/proof-status.html`](../../pages/holdouts/1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE 20000000000
gcc -O2 -o ctxcount holdouts/1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c/ctxcount.c && ./ctxcount 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE 1e9 C 3
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`](../1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B
- [`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`](../1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F; it is this table started in state C

<!-- end of related machines -->
