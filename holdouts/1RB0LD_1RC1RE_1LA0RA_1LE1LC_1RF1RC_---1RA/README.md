# 1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA

bbchallenge id 41716. One of the six-state holdouts whose halting from blank tape is open. It is a walker and
carry machine: a marker walks left and triples what it crosses, and a carry multiplies the tail by about 5/4. The
step counts of every regular sweep are exact; a hybrid simulator reached 3.2·10^12 steps without a halt.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 1RC | 1RE |
| C | 1LA | 0RA |
| D | 1LE | 1LC |
| E | 1RF | 1RC |
| F | --- | 1RA |

## The tape

A sweep starts with the head in state C on the blank cell right of the tape, which is a sequence of groups
`1^m 0` followed by `1^t` (t = 2 except right after some carries). Almost all groups are `110`; the others are
*marked*. Write the tape as items (x, m), meaning x groups `110` then the marked group `1^m 0` (m ≠ 2), followed by
the tail of q groups `110` and `1^t`. From step 49 the tape is `1 0 (110)^2 1 1 C>`: items [(0,1)], q = 2.

## Regular sweeps: the walker (exact, Lean)

When t = 2 and the last item is (x, m) with m ≠ 1, the sweep takes **10q + 23 steps** and

| last item | becomes | tail | Lean |
|---|---|---|---|
| (x, m), m ≥ 4, m ≠ 5 | (x, m−3) | q + 2 | `walk_down` |
| (x, 5) | dissolves (its groups join the tail) | q + x + 3 | `walk_down` |
| (x, 3), x ≥ 1 | (x−1, 6) | q + 1 | `walk_left` |
| (y, m') (0, 3) | (y, m'+4) | q + 1 | `walk_merge` |

So every two sweeps the 3-mark moves one group left and the tail gains three groups. A whole phase
(x, 3) → (0, 3) is 2x sweeps, q → q + 3x, in 20qx + 30x(x−1) + 56x steps.

## Carries

When the last item is (x, 1), the sweep is a *carry*. With q = 4k + r and x ≥ k + 1 (a *shallow* carry), the
item becomes (x−k−1, 6) if r < 2 or (x−k−1, 3) if r ≥ 2; the tail becomes 5k groups (r < 2) or 5k + 3 (r ≥ 2) and
ends in `1^6` when r is odd; the sweep takes 50k² + 88k + 28 steps (r < 2) or 50k² + 138k + 82 (r ≥ 2), plus 7
when r is odd. A tail ending in `1^6` is then pushed as a new item (q, 3), leaving q = 1, in 13 steps (`push`).
When x ≤ k, or when there are no items or t is not 2, the carry reaches further left and rearranges several items;
these *deep* events are simulated cell by cell (there are few of them, 9 in the first 10^7 steps and 15 in the first 3.2·10^12, but each one costs a quadratic number of cell steps, so they limit the run: the 16th, with q = 853,485, was still running when the 25-minute run stopped).

So the run alternates multiplication by 3 (walker phases) and by about 5/4 (carries), with branches chosen by q mod 4
and by whether the item before can pay: a Collatz-like system.

## Halting

The only halting transition is F0. Regular sweeps, shallow carries and pushes never use it. Deep events can: the items
(0,1) (3,3) (1,1) with q = 10 halt after 1,164 steps. So the question is whether the orbit ever produces such a
deep event. No argument for that either way is known.

## Deep carries, and why a halt is so unlikely (25 December 2026)

**Short answer.** A deep carry halts the machine only if its tail has one of a few exact lengths (corrected on 27 December: not one length, but a sparse list). The tail doubles from one deep
carry to the next, so this gets hopeless quickly. An estimate, not a proof: the machine stays **open**.

**The map** (`lean/StackMap.lean`, kernel). Write each half of the tape as the list of its blocks, `a` for `1^(a+1) 0`,
nearest first; then every group `110` is a 1. Twenty-two rules of at most 11 steps each, for all lists, turn the run into
a map on two lists (first proved by DeepMind). `halts_iff_map`: the machine halts from blank tape iff the orbit of the
map stops. `halts_iff_end`: it halts iff the head, moving right, meets a lone 1 with nothing after it.

**The simulator** (`c/stacks.cpp`). Runs of equal numbers are crossed at once, and a loop that repeats with the same
changes is done to its end at once, so a deep carry costs a few thousand operations whatever its size. It has the same
tapes as the run without jumps at 998 sweep starts in a row (570 million operations without jumps, 140,938 with). From blank tape it
went to a tape of more than 2^979 cells without a halt (6 minutes; computed). The older run of 6.87·10^934 steps below is longer.

**Which carries halt** (`py/carry_law.py law`, computed for x = 7..14 and a long gap behind the mark). Let the tape end in
a marked group with number m, then x groups `110`, then `1 0`, then a tail of q ones in the list (one more than the
number of groups `110` in it). If the tail pays for the gap (q <= 4x) the carry is shallow. If not, it passes the mark, and the machine halts in
that sweep, among the tails with q - 4x < 60, exactly when q - 4x is

| m | x even | x odd |
|---|---|---|
| 2 (`1110`) | 8 | 7 |
| 5 (`1111110`) | 9 | 10 |
| 8 | 12 | 11 |
| 1, 4, 7 | never | never |

*Corrected on 27 December 2026.* This table had rows for m = 0, 3, 6 and 9 too. They held only for the group that stood behind the long gap in that test: such a mark melts into the gap behind it, and
what halts depends on the next mark. And longer tails can halt as well: see [the whole law](#which-tails-halt-the-whole-law-27-december-2026).

So the tail must run out just behind the mark. A carry that passes several marks has one such chance at each of them.

**How often.** In a run to about 2^400 cells there were 403 deep carries, about one per doubling of the tape, and the mark was 2 (208 times)
or 5 (194 times), once 0. The closest call was q - 4x = 32, early on. If q - 4x is spread evenly, one deep carry halts with a chance of about 1/q per mark; the
sum of 1/q is 0.04 for tapes below 2^20, 3·10^-6 from 2^20 to 2^40, and 10^-114 near 2^390. Random lists agree: with numbers up to 2^4, 32 of 573
starts halted, up to 2^6 12 of 602, up to 2^8 6 of 523, up to 2^10 2 of 545, and none of 2,166 starts with numbers up to 2^13 and more.

## The carries as a map on sizes, and no halt in 10^4000 steps (27 December 2026)

**What is new.** The carries, shallow and deep, are now operations on whole blocks, proved in Lean for every size. So is the law of the deep carries that halt, for a whole family of marks. A run
of 10^4000 steps without a halt is proved (before: 10^82 in Lean, 6.87·10^934 computed). The machine stays **open**.

[`1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD`](../1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/README.md) has the same map on two lists (`next` in `lean/StackMap.lean`), only in the mirror and with another first tape.
The block rules were found there and carry over word for word.

**The block rules** (`lean/Excursion.lean`, kernel). A marked group `1110` in front of a block of groups `110` eats it: each group costs four groups on the other side and gives five (`eat`), or gives
three when nothing is left there (`walk`, the walker above). A larger marked group loses 3 (`eat3`), and a group `1 0` turns the block behind the head round (`reflect`).

**The map on sizes** (`lean/SizeMap.lean`, kernel). Take a marked group `1110`, a gap of x groups and the next marked group with m ones on one side, and a block of b = 4k + r groups on the other side.

- If k < x, the block b is used up. The gap becomes 5k + 0, 2, 3, 5 groups for r = 0, 1, 2, 3, then a new marked group (6, 6, 3, 3), then the x − k − 1 groups that are left (`stop0` to `stop3`).
- If b ≥ 4x + 2m/3 + 4 and m is a multiple of 3, the gap and the mark are used up and leave 5x + m + 4 groups on the other side (`pass`).

These two cases are 95% of the operations in a run of 20 million (`py/sizes.py run 40`).

**Which deep carries halt.** `carry_halts` and `carry_halts'` prove the first halting tail for every mark 3j + 2. The next section has all of them.

**The long run** (`long_run`, `lean/LongBound.lean`, `check_long.sh`): no halt in the first **10^4000 steps**, 110 million operations by `native_decide` with compiled code. The step count is a lower bound. The
kernel alone gives 10^9 steps (`short_run`, `lean/LongRun.lean`).

**How close it comes.** In a run of 20 million operations (blocks of up to 2^2959 groups) the last block of the tape was in use 9,995 times, and 5,816 times it was long enough for the gap. The halting tails for the marks 2 and 5 have
b − 4x = 6 to 9 in these sizes (b = q − 1). The smallest values met were 3, 31, 41, 73, 76, 85, 114 and 141, all with gaps below 300.

    holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/lean/check.sh && holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/lean/check_long.sh     # 30 s and 3 min
    python3 holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/py/sizes.py check        # 30 s
    python3 holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/py/sizes.py run 40

## Which tails halt: the whole law (27 December 2026)

`carry_law` and `carry_never` in `lean/DeepCarry.lean` (kernel), for all sizes. A carry has a tail of q = b + 1 groups, a gap of x groups, a mark with number m and a gap of y groups behind the mark.

- **m = 3j + 1:** the carry never halts (if 4y > b). The head comes back to the end of the tape.
- **m = 3j + 2:** the carry halts exactly if b is one of the numbers t0 < t1 < t2 < ... (if 5y ≥ 2b + 2). Otherwise the head comes back.
- **m = 3j:** the mark melts into the gap behind it, so this depends on the next mark. See [the melting marks](#the-melting-marks) below.

The numbers come from a small map. With B = 5x + 3j + 7 = 4k + r:

    t0(x, j) = 4x + 2j + 6 + (B mod 2)
    t(n+1)(x, j) = 4x + 2j + 7 + (B mod 2) + t(n)(x', j')
    x' = 5k + 0, 2, 3, 5  and  j' = 1, 1, 0, 0  for r = 0, 1, 2, 3

The reason: a tail that passes the mark leaves a block of B groups. This block cuts the long gap and makes a new gap x' and a new mark (6 or 3) there. The rest of the tail then stands before the new gap just
as the whole tail stood before the old one.

| x | m | the values q - 4x that halt |
|---|---|---|
| 0 | 2 | 8, 56, 353, 2,212, 13,831, ... |
| 7 | 2 | 7, 226, 1,595, 10,155, 63,652, ... |
| 7 | 5 | 10, 248, 1,736, 11,033, 69,143, ... |

**What this says about the question.** The new gap is more than six times the old one, so t(n) > 4 · 6^n · x (`far_apart`). Below any length Q a carry has only about log Q dangerous tails, one for each mark that the tail
meets, new marks included. This is the count the estimate above uses, so the machine still halts only by a coincidence. The law does not exclude one.

    python3 holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/py/carry_law.py tails        # the law against single moves, 30 s

### The melting marks

`melt_never` and `melt_law` in `lean/Melting.lean` (kernel), for all sizes. A mark m = 3j is worn down to a plain group `110`. The gaps before and behind it become one block, and the head goes on to the next mark. An old mark 3i + 1
melts in the same way when the head comes to it with such a block. So the head passes a row of melting marks (of any length), until it meets a mark that does not melt. Let that mark have a long gap behind it.

- **It is 3i + 2:** the carry never halts.
- **It is 3i:** the mark turns the whole block round, and the carry halts exactly if b = P + c, for a sparse list of numbers c. P is what the tail pays on the way, and B is the length of the block that is turned round:

      P = 4x + 2j + 4 + 2 · (the sum of i over the melting marks) + 2i
      B + 1 = 5x + 3j + 6 + y + (the sum of 3i + 1 + gap behind it over the melting marks) + 3i
      c = B mod 2,  or  c = 1 + (B mod 2) + t(n)(x', j')  with x', j' from B as above

With this the law covers every kind of mark, as long as the gap behind the last mark that the tail meets is long. In the computed run the mark was 3j only once in 403 deep carries.

    python3 holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/py/carry_law.py melts        # 10,311 cases against single moves, 25 s

## Status and evidence

Open.

| result | level | where |
|---|---|---|
| the four walker sweeps and the push, for every tail length and every tape further left | kernel | `lean/Rules.lean` (`walk_down`, `walk_left`, `walk_merge`, `push`), generated by `py/gen_rules.py` |
| no halt in 10^4 / 10^7 steps | kernel / native | `lean/Blank.lean` |
| shallow carry formula: 1,111 random carries (and 1,023 walker sweeps, 488 pushes) against cell-by-cell sweeps; the model against every sweep start of the first 10^7 steps from blank | trusted | `py/walker.py check` |
| the hybrid simulator (unbatched) matches every sweep start of the first 3·10^7 steps of the direct run; batched and unbatched agree | trusted | `c/walker.c` |
| no halt in 3.2·10^12 steps | trusted | `c/walker.c` |
| a deep-event configuration that halts | trusted | `py/walker.py check` |

## One table, two starts (25 December 2026)

Started in state D (not A), this machine's table follows the run of [`1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD`](../1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/README.md) in the mirror, except for a few extra steps where the tables differ. This is proved in Lean (kernel, `../two-starts/lean/Marker.lean`).

So rules proved for one run can be reused for the other. The two starts differ, and the runs did not meet in 5·10^8 steps, so this does not
tie the two halting questions. All pairs of this kind: [`two-starts`](../two-starts/README.md).

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/lean/check.sh
python3 holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/py/gen_rules.py > holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/lean/Rules.lean
python3 holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/py/walker.py check
gcc -O2 -o walker holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/c/walker.c && ./walker 1e12 1
python3 holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/py/carry_law.py blank; python3 holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/py/carry_law.py law
g++ -O2 -std=c++17 -o stacks holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/c/stacks.cpp -lgmpxx -lgmp && ./stacks check 45 && ./stacks run 60     # needs libgmp-dev
./stacks random 4 6 45 7 100000
```

## Pages

- [`pages/holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/explainer.html`](../../pages/holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/explainer.html)
- [`pages/holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/proof-status.html`](../../pages/holdouts/1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/proof-status.html)

## For later

1. A proof needs to exclude a few exact tail lengths at every deep carry. The parities alone do not do it: q - 4x takes the
   values around the bad ones freely in the random lists. No invariant is known.
2. (Done for every kind of mark with a long gap behind it, 27 December 2026.) Follow a tail over several old marks 3j + 2 that stand close together.

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 6, runs from blank tape without a halt to 1.12·10^18 machine steps (exact; tape:
1,383,458,352 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(16,200,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA 6 1000000000000000 run.ck 300`.

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the right. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).

## A long run by Lean's kernel alone (27 December 2026)

No halt in the first 10^15 steps (`long_run`, `lean/LongKernel.lean`, kernel). `tools/py/ruletable/ruletable.py` finds a table of
646 rules, each rewriting a stretch of tape around the head (words and runs with open counts), whatever lies beyond it.
One more digit of the counter takes one more rule, a chain of two earlier ones.
The kernel checks every rule against the machine and then runs the table for 6,144 uses of rules from the blank tape
(`tools/lean/TM/RuleTable.lean`). There are longer runs with compiled code (`native_decide`); this one trusts only the kernel.
