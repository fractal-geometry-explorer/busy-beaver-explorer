# 1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC

bbchallenge id 135376. One of the six-state holdouts whose halting from blank tape is open. **Its rounds act on
a list of blocks of 1s by a recursive base-6 digit rule, now written down completely (computed; checked against
direct simulation on thousands of block lists, part of it proved in Lean): even blocks grow by 5/2, odd blocks are
divided by 6 digit by digit, and a round halts only when a digit recursion runs off the end of a number. The orbit
from blank tape never has more than two blocks; the map has been iterated for 1,000,000 rounds without a halt.**

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RD |
| B | 1LC | 0RD |
| C | 1RF | 1RB |
| D | 1LE | 0RA |
| E | 0LB | 0LE |
| F | --- | 0RC |

## What it does

A *round start* is the head in state B at the left end of the tape, which is a list of blocks of 1s:

    (a, b, c, …)  =  B> 0 0 1^a 0 1^b 0 1^c …          E n = (n)

One step later the tape is a **phase state** with `i = 0`, `x = a`, `R = (b, c, …)`:

    P(i, x, R)  =  w^i C> 0 1 0 1^x 0 R            w = 10101

A round is a walk through phase states. Each `w` becomes five 1s when the round ends, so `i` counts fives.

**T1, odd `x ≥ 7`** (Lean, `odd_sweep`, `odd_sweep_new`, for every tape on both sides): one sweep takes six 1s off
the block, writes a `w` and adds one to the next block (or makes a new block of one 1):

    P(i, x, y:R)  →  P(i + 1, x − 6, (y+1):R)

So an odd block is divided by 6: after `q = ⌊x/6⌋` sweeps the next block has grown by `q` and `x mod 6 ∈ {1, 3, 5}` is
left.

**T3, even `x ≥ 2`**: the block is rewritten as `w 0 (01)^k 0`, then a whole **nested round** runs on the blocks `R`
to its right, and its first result block `B0` is merged into what is left of `x`:

    P(i, x, R)  →  P(i + 1, x − 2 + B0, B')        B0:B' = nested round on R   (0 and nothing if R is empty)

With nothing on the right this is the proved even sweep `x → x − 2` (`pass`), which gives `n ↦ 5n/2 + 1`. One
exception: at top level `P(i, 2, y:R') → P(i, y + 3, R')`.

**Ends.** When `x` is 0, 1, 3 or 5 the round (top level or nested) ends; "`c +` round" adds `c` to the first block of
that round's result:

| `x` left | top level | nested |
|---|---|---|
| 0 | `5i + 1` (only with `R` empty; `(0, …)` itself halts) | `5i` if `R` is empty, else `5i +` nested round on `(y+1):R'` |
| 1 | **halts** if `R` is empty, else `5i + 2 +` top-level round on `R` | `5i` if `R` is empty, else `(5i + y) : R'` |
| 3 | `(5i + 6 + y) : R'` (`5i + 6` if `R` is empty) | `5i : (y+1) : R'` (`5i : 1` if `R` is empty) |
| 5 | `(5i + 6) : (y+1) : R'` | **halts** if `R` is empty, else `5i + 7 +` nested round on `(y−1):R'` |

(`R = y:R'`.) The top-level ends 2 (`end2`), 3 (`end3`, `end3_new`), 5 (`end5`, `end5_new`) and the halt at 1
(`halt1`) are Lean theorems for every `i`, `y` and tape to the right. The nested rules, the exception and so the map
as a whole are **computed**: `py/roundmap.py check` compares the map with direct simulation (`c/evc.c`) on random
lists of up to six blocks (more than 15,000 lists tried, blocks up to 3000): no mismatch.

**One block.** For a single block the recursion unrolls to the table found earlier: write
`n = 6^j · m + (6^j − 1)/5` with `m ≢ 1 (mod 6)` (`j` trailing base-6 digits 1). Each trailing digit 1 is a top-level
end with `x = 1`, which hands the rest of the number, `⌊n/6⌋`, to a new round:

| `m` | next round start |
|---|---|
| `0` (n = 0, 1, 7, 43, 259, …, base-6 repunits) | **halts** |
| even, `m > 0` | `E (n + 3m/2 + 1 + j)` |
| `m ≡ 3 (mod 6)` | `E (n + 3 + j)` |
| `m = 6q + 5` | two blocks `(n − q + 1 + j, q + 1)` |

**Two blocks.** `(a, b)` with `a` odd is the same with `b` added to the quotient. With `a` even the second block is
run as a nested round first (`T3`): for even `b` it comes back as `5b/2`, so `(a, b) → P(1, a − 2 + 5b/2, ())`; for
`b = 6t + 3` as `5t` and a new block `t + 1`; for `b = 6t + 1` as `6t`; for `b = 6t + 5` as `5t + 7 +` the nested round
on `t − 1`, which **halts for `b = 5`** (and `b = 41, 257, …`: `t − 1` again of that form down to `t = 0`). A round
that starts with at most two blocks ends with at most two (every case of the table), so the orbit from blank tape
stays in one or two blocks.

**From blank tape** (`py/roundmap.py orbit`; the first 18 rounds agree with direct simulation, 3.4·10¹⁰ steps):

    E 2 → E 6 → E 16 → E 41 → (36, 7) → E 106 → E 266 → E 666 → E 1666 → E 4166 → E 10416 → E 26041
        → E 32553 → E 32556 → E 81391 → (79133, 2261) → (65946, 15450) → E 130718 → E 326796 → E 816991
        → E 851035 → (827398, 23640) → E 2216246 → …

Each round costs about `n²` steps (a sweep crosses the block), so the tape grows like the square root of the step
count on the right, and the left end barely moves. That is the exp/sqrt shape the triage saw.

## Does it halt?

Open, and now provably a question about one explicit map: **`halts_iff` (`lean/DMMap.lean`, Lean kernel) proves
that the machine halts from blank tape if and only if the orbit of `next` from `C(0, 2, 0)` reaches `none`**, where
`C(k, a, b) = 0^∞ (10101)^k C> 0 1 0 1^a 0 1^b 0^∞`. The map `next` is the one in DeepMind's cryptids
(`M_1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_HHH0RC.lean`, commit 3647718, proved there with Mathlib); the proof here is
separate, on this repository's definitions, with core Lean only: 24 symbolic rules (`lean/DMRules.lean`, generated by
`py/dmrules.py`), a sweep over a stack of blocks `1`, `01`, `10101` on the left (`sweep`), and the drain of a run of
ones in state B, a recursion proved by strong induction (`drainB`, `B_drain`). Axioms: `propext`,
`Classical.choice`, `Quot.sound`. Its orbit starts `(0,2,0), (0,6,0), (1,4,0), (2,2,0), (0,16,0), …, (0,41,0),
(1,35,1)`: the rounds `E 2, E 6, E 16, E 41, (36, 7)` below, one sweep at a time.

* **Proved (Lean, kernel):** `even_round` (every even round `E (2p+4) → E (5p+11)`); `reaches_26041` (the first
  eleven rounds from blank tape); the odd sweep `T1` and the top-level ends 2, 3, 5 and the halt at 1, for all
  counts and any tape around them (`lean/Rules.lean`, generated by `lean/rules.py` with
  `tools/py/bbtools/symtm.py`). Axioms: `propext`, `Quot.sound`.
* **Computed:** the complete round map (`py/roundmap.py`), compared with simulation as above; its orbit from blank
  tape for **1,000,000 rounds without a halt**: by then the block has about 205,000 decimal digits (680,000 bits),
  and about 23% of the rounds start with two blocks.
* **Heuristic:** a round halts only when a digit recursion ends exactly: at top level the number left after
  stripping trailing base-6 digits 1 must be 0 (the block is a repunit), in a nested round after digits 5 the
  quotient must come down to 0 in the same way. For a block of `D` base-6 digits both have chance about `6^−D`,
  unless the second block is small, and second blocks are quotients of the first by a small power of 6, so they are
  long too. The chances summed over the rounds beyond the ones already computed are astronomically small: the
  machine very probably never halts, but a proof would have to exclude repunit-like numbers on a `5/2`-type orbit,
  which is a Collatz-like question.

## Few single blocks halt (27 December 2026)

The map can be started from one block of a ones, `C(0, a, 0)`, for any a. The run from blank tape does this with a = 2.

**Lean (`few`, `lean/Few.lean`, kernel).** For every R: of **all** a, fewer than **7^(R + 1)** halt within R + 1 turns. A turn is a row of DeepMind's map with
its division by 6 done at once, or one level of the nested recursion. If a start never halts in turns, the machine runs for ever from it (`never`).
For example, of the a below 2^1,000,000 fewer than one in 10^13,000 halts within 340,000 turns, and a random start grows by about 150,000 bits in that time.

**Why few halt.** Take a < a' whose runs make the same kinds of turns (six kinds). The number k is then equal in both runs, the block a is smaller in the first
run, and the second block b is smaller too, or 0 or 1 in both (`Ord`). A halt fixes a = 0, or a = 1 with b ≤ 1, or b = 5 inside the recursion. It cannot
come in both runs. So at most one start belongs to each history. The counting is `count_all` in `tools/lean/TM/History.lean`.

**Starts that never halt** (`eleven`). `C(0, 11, b)` becomes `C(0, 11, b + 2)`, for every b. So these tapes never halt, and neither do the
starts that come to one of them, such as a = 4.

**Counts** (`py/few.py`). Of the a in [2^j, 2^(j+1)) for j = 2, ..., 13: 1, 1, 2, 5, 5, 6, 3, 3, 9, 6, 5, 12 halt within 1,000 turns, and 1, 1, 0, ..., 0 come to
`C(0, 11, b)`. A random a of 2,000 bits gains about 458 bits in 1,000 turns.

The theorem counts starts. It does not say whether the blocks on the run from blank tape are among the rare ones. The machine stays open.

## No halt in 10^50,000,000 steps, in Lean (27 December 2026)

The map `next` of `lean/DMMap.lean` looks at a and b modulo 2 and 6 and divides by them. From a state with one large number n on, k, a and b are all m·n' + b,
where n' are the base-6 digits of n not yet read, so they can be kept as pairs (m, b) in the state of a walk on the one number n'.

- `tools/lean/TM/RadixWalk.lean`: such walks in any number base. The last half of the digits decides the first half of the passes, and so on down; every jump is proved
  (`run_sound`, kernel).
- `lean/Jump.lean`: the map as such a walk in base 6 (`rule`). The loops `a → a − 6` and `a → a − 2` are made at once, and the recursion of `drainB` one call at a time.
- `lean/JumpRun.lean` (`native_decide`, compiled code, 13 minutes, `lean/check_jump.sh`): 602 steps from C(0, 2, 0) one by one, then jumps until a is larger than 10^50,000,000. The tape
  then holds a ones in a row, so **there is no halt in the first 10^50,000,000 steps.** Before: 10^86,900 in Lean, and 1,000,000 rounds (205,000 digits) by a program.

## For later

1. Done differently: `lean/DMMap.lean` proves a halts-iff map one sweep at a time (see above), so the round map of
   `py/roundmap.py` is not needed for the reduction. Proving that `roundmap.py` agrees with it would make the
   base-6 description a theorem too.
2. Iterate further (the map costs a few big-number divisions per round) and make the heuristic quantitative.

## Files

- `lean/Rules.lean` (generated by `lean/rules.py`): the symbolic rules of an even round, four concrete runs, the odd
  sweep and the top-level ends.
- `lean/Macro.lean`: `passes`, `even_round`, `reaches_26041`.
- `lean/DMRules.lean` (generated by `py/dmrules.py`) and `lean/DMMap.lean`: the halts-iff map `halts_iff`.
- `c/evc.c`: runs the machine from a list of blocks to the next round start.
- `py/rounds.py`: the one-block rule, its check against simulation, and the orbit from blank tape by simulation.
- `py/roundmap.py`: the complete round map on lists of blocks, its check against simulation, and its orbit.

## Status

Open. See above; the claims with what each rests on are in `status.json` and the proof-status page.

## Pages

- [`pages/holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/explainer.html`](../../pages/holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/explainer.html)
- [`pages/holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/proof-status.html`](../../pages/holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/lean/check.sh
holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/lean/check_jump.sh      # 10^50,000,000 steps, 13 minutes
python3 holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/lean/rules.py | diff - holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/lean/Rules.lean
python3 holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/py/rounds.py check 2000
python3 holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/py/roundmap.py check 3000 40 4
python3 holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/py/roundmap.py orbit 100000
```
