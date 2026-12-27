# 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB

bbchallenge id 164326. A marker 0 drifts left through a long alternating sea while a counter at the left end, written in pieces <code>1110</code>, counts the sweeps; when the marker reaches the far end the sea is reset, a little longer.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RB |
| B | 0LC | 0RA |
| C | 1LE | 1LD |
| D | 0LE | --- |
| E | 1LF | 0LC |
| F | 1RA | 1LB |

## What it does

Stop the run when the head reaches a new cell (`a = 10`):

    94,109,254  B>0 1^2 a 1^2 a 1^2 a 1^2 a^2 1^2 a^24 1^2 a^643 0 a^362
    94,966,670  B>0 1^2 a 1^2 a 1^2 a 1^2 a 1 a^1034
    94,968,812  a 0 a^2 0^2 a 0^2 a 0^2 a 0^2 a 0^2 a^1033 1 B>0        (right end)
    95,857,069  B>0 1^2 a^2 1^2 a 1^2 a 1^2 a 1^2 a 1^2 a^791 0 a^243
    97,110,957  B>0 1^2 a 1^2 a^2 1^2 a 1^2 a 1^2 a 1^2 a 1^2 a^62 0 a^972

A marker 0 in an alternating sea `a^x 0 a^y` moves left; a counter of pieces `1^2 a^k` at the left end grows only
when it gains a piece, and between left growths x fell by 243 (79 times), 81 (70), 27 (34), 9 (8), 729 (6) in the first
10^8 steps, with 143 resets. The sweep counter of `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`, mirrored.

## Halting

D1 halts; D is entered only from C1 (`1LD`), so a halt needs `1 C>1`. In the first 10^8 steps D was entered
74,578 times, always on a 0 (`c/sstat.c`). Open.

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in 10,000,000 by `native_decide`; `../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/lean/ListBlank.lean`, `ListLong.lean`: no halt in 10^9 steps by the kernel, in 10^21 by `native_decide`. C: no halt in 10^9 steps (`tools/c/triage.c`) and in 10^15 steps (`c/mrun.c`, exact macro simulation). The structure described here is observed, not proved.

## First look

Growth class **power/power** (left: power, exponent 0.345; right: power,
exponent 0.298). After 1,000,000,000 steps: 4,657 cells visited (3,548 left of the
start, 252 right), 2,326 ones.

- left, step 967,979,530: `B>0 1^2 0 1 0 1^3 0 1 0 1^3 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- left, step 985,355,520: `B>0 1^3 0 1^3 0 1^3 0 1 0 1^3 0 1^3 0 1 0 1 0 1 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 977,920,311: `1 0^2 1 0 1 0^3 1 0^3 1 0 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 999,091,125: `1 0^2 1^2 0^3 1 0^2 1 0^3 1 0^3 1 0 1 0^6 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `




## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 2.89x10^9 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 4 checkpoints, the last at 1.00x10^9 steps. No trip-level jump was used in this run, only the shift rules over repeated words (exact by induction, but the program is not verified).

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB 400
```

## Skipped cells and zero lists (27 December 2026)

Same table, so the results in the section of this date of [`../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md`](../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md) hold here too: a halt
needs two skipped cells with nothing but digits `0a` between them in every case tried, and none of 182,000 random tapes whose digits are all 0
halts. This run joins that of the machine named above near 1.3·10^13 steps, so the same statement decides both. This machine stays open.

## One inequality that almost carries itself (27 December 2026)

Same table (in a mirror), so the second section of this date in [`../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md`](../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md) holds here too. On a clean reset tape let V be the
number the base-3 counter shows and S the main sea plus the gaps between digits, weighted by place value. None of 9.7 million random
tapes with V at most S (in every place) halts, and 263 of the 113 million clean tapes after them leave that set, at most three resets
after the start. If "V at most S never halts" is true for all lengths, this machine never halts. It is not proved.

## Pages

- [`pages/holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/explainer.html`](../../pages/holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/explainer.html)
- [`pages/holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/proof-status.html`](../../pages/holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/proof-status.html)




## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/lean/check.sh
gcc -O2 -o mrun holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/c/mrun.c && ./mrun 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB 2 1000000000000000
gcc -O2 -I tools/c -o sstat holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/c/sstat.c && ./sstat 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB 100000000
```

## Sweeps, digits and a FAR attempt (14 December 2026)

Observed, not proved (C simulation from blank tape; `a` = `10`, `aK` = `(10)^K`). Snapshots 97 steps apart near step 4·10^6:

    B:  a1 0 a2 00 a2 00 a1 1 a1 0 a2 00 a21 0 a1 0 a53 1 [B]  a236 0 a44
    E:  a1 0 a2 00 a2 00 a1 1 a1 0 a2 00 a21 0 a1 0 a283  [E] 1 a5 0 a45
    B:  a1 0 a2 00 a2 00 a1 1 a1 0 a1 1 a1 0 a22 00 a7 1 [B]  a281 0 a45

- **Sweeps.** The tape is a counter, a sea `a^x`, a marker `0` and a sea `a^y`. The head runs A/B to the right across the
  whole sea to the marker and C/E back to the counter; each such sweep moves the marker one pair left (x - 1, y + 1) and
  adds one to the counter.
- **Digits.** Read at the moments B bounces at the marker, the counter is `100` followed by digits
  `a^k 1000`, `a^k 1100`, `a^k 0100` (values 0, 1, 2) with a width k >= 0 of their own; the low digit cycles 0, 1, 2 and
  carries left, and an all-2 counter rolls over to all 0 with one more digit, as BEC's `find3ary.py` found. 92% of the
  687,597 marker events of a run from blank tape (15 minutes of C simulation) parse this way; the rest are mid-carry or mid-reset.
- **Rounds.** When x reaches 0 the marker runs into the counter, and what happens depends on the low digit; see
  the next section (an earlier version of this note said the counter is always reset to all-0 digits, which is wrong).
- **Right of the head** the tape is always `H (A S)* A` then blanks, with `A = (10)^k`, k >= 1, `S` in {`0`, `1`,
  `11`} and `H` one of 11 short words (`''`, `0`, `00`, `000`, `001`, `0011`, `01`, `011`, `1`, `11`, `111`): every
  configuration of the first 10^8 steps (`c/rwords.c`), and every one of 100 runs restarted from real configurations
  with the sea lengths changed by up to 3 on both sides (`far/perturb.cpp`). None of 300 such perturbed runs halted
  within 2·10^7 steps.

**FAR does not close with this grammar** (busycoq's FAR: the left of the head exact, the right abstracted by a DFA;
`far/mkdfa5.py`, `far/chk.cpp`). Every variant tried fails within a few thousand events: the grammar as is; with sea
lengths counted exactly up to 32; with the number of separators counted up to 16; with the right word exact up to 16
cells; and the mirrored version on the left words (`H (A S)* A T`, 10 separators). The reason is visible without FAR:
FAR may replace the right part by any word of the same DFA class whenever the head moves right, and
`far/reswap.cpp` shows that doing this at random times (every ~50 steps) makes the machine leave the grammar in 153 of 200
runs with the 13-state DFA and halt in 18 of 1,000 runs with a 210-state refinement. So a FAR certificate needs a DFA that ties the marker
and the counter together, which is the arithmetic of the rounds, not a token grammar.

**Not the T45 clock.** Brainstorm item 24 asked whether the clock lemma of `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`
(three transitions away: A1, B1, F1) ports. It does not: that lemma is about B-calls that return in E and letters
`1 x 1^(2j-1) 0` of a doubling gear, and here B1 = `0RA` and F1 = `1LB` give a sweep counter with no such calls.

## The whole machine as a pass and a carry automaton (14 December 2026, part 3)

Every time this machine is in state C, the cell to its right is 0, because C is entered only by `B0` and `E1`, which
write 0 and move left. So the run alternates between two phases, and [`busycoq/G13Rules.v`](busycoq/G13Rules.v) proves
every rule of both for arbitrary surrounding tape:

- **A phase** (`a_01`, `a_11`, `a_00`, `a_10`). A and B move right two cells at a time, turning `01` into `10` and
  `11` into `00`, until the second cell of a pair is 0. Then the machine is in state C with a 0 to its right.
- **C phase, the carry automaton.** Read the tape leftwards from the head. The word there matches exactly one of nine
  suffixes (`reset/carryrules.py` finds the list by exhaustive search):
  - `000`, `1100` and `11001` rewrite a few cells and go back to the A phase (`c_000`, `c_1100`, `c_11001`).
  - `10`, `0001`, `101`, `0100` and `01001` rewrite a few cells and give a C configuration further left
    (`c_10`, `c_0001`, `c_101`, `c_0100`, `c_01001`).
  - `11` halts (`c_11`).

So **the machine halts exactly when a carry meets `11`**, and the digit counter below is one family of tapes on which
these rules act. The "shifted-grid carries" of the round ends are these same rules read one cell off the digit grid.
For example, the low digit `(0,0)` at a round end is removed by `a_00`, `c_0001` and `c_10`. The carry then reads the
next digit's tail shifted by one cell: `1000` continues with `c_0001`, `1100` stops with `c_11001`, and `0100`
continues with `c_01001`.

**Toward a closed set (not found).** The carry moves left and rewrites only a few cells near the head, so the
set of left words from which it halts is regular. `reset/carryhalt.py` lists its minimal members: 379 words up to
14 cells, all of which begin with `11` (`11`, `1110`, `11101`, `110001`, `110100`, ...). So a carry can halt only on
a `11` that is already on the tape, and only if it reaches that `11` at the right offset. The tape does contain
`11`: in the tails `1100` and in the separators. In the first 3·10^6 steps, 735,314 carries start. 186,780 have no
`11` to their left, and 513,980 are 20 cells or more from the nearest one. Of the rest, nearly all are an even
number of cells from it (about 3,200 to 4,300 for each even distance from 2 to 18), and odd distances occur only 60
to 114 times each. These are the off-grid stretches. A closed set that proves non-halting must therefore track the
offset (parity) of each `11` relative to where carries start. Two earlier results say that no regular set of the
kinds tried does this:
- The generic regular searches already swept over this machine found none (FAR learners, `armc` up to 3·10^6 states,
  WFAR, `tokfar`, `blkfar`; see `tools/far/README.md` and `tools/wfar/README.md`).
- `far/reswap.cpp` above shows that a set which leaves the sea lengths free contains halting tapes.

So the offset seems to depend on the sea lengths, and the likely route is a non-regular invariant: the digit counter
with its odd defect words, closed under the two phases and proved by induction like `carry`.

**Round ends with a 1 low digit and a separator on the right** follow three short patterns. They were checked by
simulation on several digit lists, not proved. In each, the digit `(k,1)` becomes `(k-1,0)` followed by a lone `0`
(an odd-length word, which is what shifts the grid), and the right sea up to the separator moves left:
- With separator `0`, the separator becomes the new marker.
- With `1`, the marker stays and the separator becomes `1011`.
- With `11`, the whole right side moves left.

## Rule lemmas and the round end (14 December 2026, part 2)

[`busycoq/G13Rules.v`](busycoq/G13Rules.v) proves the counter's rules for every digit list, every sea length and
(except `transfer`) every right side (Coq 8.20.1 on busycoq BB6 at 1db1e73, `sh busycoq/check.sh /path/to/busycoq`, a
few seconds; `Print Assumptions` gives "Closed under the global context" for all four theorems). Write `Kg ds x R` for
the tape `100`, the digits `ds`, `(10)^x`, head in A, `00`, then `R`:

- `sweep_g`: `Kg ds (1+x) R ->+ Kg (inc ds) x (10 R)`. One bounce at the marker, a pass left over the sea, the carry
  (`inc0`, `inc1`, or `mark`, a pass over the digit's own width and the carry into the next digit, then `unmark`; an
  all-2 counter rolls over at the top with `roll`), and a pass back right.
- `pop_g`: `Kg ((1+k,0)::ds) 0 R ->+ Kg (inc ds) k (101010 R)`. A round that ends on a 0 low digit of width k >= 1
  removes that digit, increments the rest, and starts a round of length k.
- `low2b`: `Kg ((2+k,2)::ds) 0 R ->+ Kg (inc (inc ds)) k (10111010 R)`. A round that ends on a 2 low digit of width
  at least 2 removes it, adds 2 to the rest, starts a round of length k, and leaves the separator `111` on the right.
  (`low2` is the first half of this for any width.)
- `transfer`: `Kg (L <* 1100) 0 ((10)^(1+y)) ->+ L <* 100 <* (10)^(1+y) {A}> 001`. A round that ends on a 1 low
  digit, with only sea on the right, moves the whole right sea to the left. The `100` left behind looks like the top word.

**Which round ends these cover.** `reset/bounces.c` prints the bounces near each round end, and `reset/roundends.py`
sorts the 1,391 round ends of the first 2·10^9 steps from blank tape
([`reset/roundends_2e9.txt`](reset/roundends_2e9.txt)): `pop_g` 479, `low2b` 194, `transfer` 128 (801 proved),
then 229 with a 1 low digit and separators on the right, 192 with low digit `(1,2)`, 90 with `(0,0)`, 74 with `(0,2)`
and 5 others.

**Where the new widths come from.** In the proved cases the widths of the remaining digits do not change: a digit is
removed and its width becomes the next round's length. The widths change only in the other cases. In the three traced so far, the carry leaves the digit grid. After `low2` (low digit `(0,2)`), the head reaches the counter in state B instead of in the carry state,
so the carry starts one cell to the left of a digit boundary. After `(1,2)` the head arrives in state D. After `transfer`
the leftover `100` puts the next carries next to a word that is not a digit. The cases `(0,0)` and 1 low digit with
separators are not traced yet. A carry that starts off the digit grid
reads the digits shifted by one cell. That shifted reading is the "converting region": it rewrites the digits it
passes, and what it writes depends on the digits it meets. The table of 365 excursions
([`reset/excursions_2e9.txt`](reset/excursions_2e9.txt), `reset/excursions.py`) shows the effect. x + y is kept in all
but 3, and the digit part grows by 2 + 4j cells (6 cells 131 times, 10 cells 128, 14 cells 65, 18 cells 25, 2 cells 13,
other 3). The new widths are not a simple function of the old ones: `1c 5b 2b 8c` (most significant first, a/b/c =
value 0/1/2) becomes the single wide digit `1a 26b`, while `0c 1c 2c 8c` becomes `1a 2a 5a 8a`. A rule for the new widths
needs lemmas for the carry on the shifted grid. These would be the next step: carry rules on the shifted digit words,
with the same kind of proof as `carry`.

## Later

- Use the carry automaton to find which tapes can bring a carry to `11`: a regular set closed under the two phases would prove non-halting.
- Decode the left counter exactly and compare with `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`.
- Accelerate the sweeps of a round to run far beyond 10^15.
- BECv1 and IndBEC (5 December 2026): BECv1 fails at its binary carry rules (`HL2`, `HL4`, `HE0`) for this table, and no
  binary counter of that shape exists here. The time limit was its start goal simulating forever. The counter is ternary
  and matches the four digit rules of IndBEC's `side_3ary_Pos_inc_rule`, but it wraps from `T d2^k` to `T d0^(k+1)`, so the
  rule's top-end clauses fail. See [`tools/busycoq_templates/bec/`](../../tools/busycoq_templates/bec/README.md).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`](../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md): rename A→D, B→E, C→A, D→F, E→B, F→C and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`](../1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/README.md): rename A→C, B→D, C→E, D→F, E→A, F→B and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->
