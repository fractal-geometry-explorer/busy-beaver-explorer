# 1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA

bbchallenge id 39050. A register machine on the tape: blocks of 7-cell words w = 1111110 and long runs of 1s, which phases of bounces at the left end drain one into the other at fixed rates (one w becomes fifteen 1s), with new registers appearing as the tape grows.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 1LC | 0LE |
| C | --- | 1LD |
| D | 1LE | 1LB |
| E | 1RA | 0LF |
| F | 0RD | 1LA |

## What it does

Words `w = 1111110`, `x = 111110`. The tape is a few registers: blocks `w^a` and runs `1^b`, separated by `0 0`, plus
a nearly fixed right end. Step 2,001,556 (head at the left end):

    [A1] 1 0 0 w x w^103 0 0 1^424 w^2 x^105 0 0 1^2 w x^2 0 0 1^10

**Phases** (observed, sampled with A at the left end):

- drain: `w x w^a 0 0 1^b R -> w x w^(a-1) 0 0 1^(b+15) R` every 3 visits (+8 cells);
  e.g. a = 103, 102, 101 with b = 424, 439, 454 at steps 2,001,556, 2,016,698, 2,031,696;
- build: `w x w^a 1111 0 w^c 0 0 1^b R -> w x w^(a+2) 1111 0 w^(c-3) 0 0 1^(b+15) R`.

Later tapes hold more registers, e.g. step 1,366,620,342 (55,573 cells):
`1 0^4 x^2 w^19 1^4 0 1^4 0 w^2279 0^2 1^11707 w x w^2311 0^2 1^11514 w^2 1^9 w^2 0^2 1^5`.

**Proved** (`lean/Rules.lean`): the eight shift rules across rotations of `w` and `x` (A, E right; B, C, D, E left).

## Decode (9 December 2026)

**Representation.** At a *canonical visit* the head is in A on the leftmost cell and the tape is

    0^inf A> P X,    P = 0 1 0 0 w 11110 x   (w = 1111110, x = 111110; the prefix P is fixed)

and X is a **list of levels** `w^a 0 0 1^b 0` (a block of words, a separator, a run of ones), with a little junk
between some of them (`6 10`, `00 5`, `6 4`, ... below, writing `k` for the word `1^k 0`). The far end of X is one
of three short tails (`00 10 6 00 1^5`, `6 15 6 00 1^5`, `5^2 00 5 00 5 6 00 1^5`). The head only works on the first
level and the start of the second; levels further right wait.

**Macro rules** (canonical visit to canonical visit; `R` is any tape):

| rule | from | to | steps | evidence |
|---|---|---|---|---|
| drain | `w^(a+3) 00 1^b 0 R` | `w^(a+2) 00 1^(b+15) 0 R` | 144a + 742 | kernel `drain_c`, `drain_iter` |
| build | `w^(k+1) 11110 w^(c+3) 00 1^d 0 R` | `w^(k+3) 11110 w^c 00 1^(d+15) 0 R` | 144(k+c) + 1042 | kernel `build_c`, `build_iter` |
| build2 | same with `11110 11110` | same | 144(k+c) + 1198 | kernel `build2_c`, `build2_iter` |
| drain end | `00 1^b 0 R` (prefix `... w 11110 x`) | prefix `... w x 11110`, `1^(b+6) 0 R` | | kernel `drain_all` |
| rebuild | `1^B 0` then the next level, `B = 12q + r` | see below | | kernel `rebuild`, `rebuild_barrier` (27 December) |

So a block of a words drains into its run (+15 ones per word); then the run, of B ones, is **rebuilt**: it becomes
q = floor(B/12) words (via x words: the run is cut into x's, and each pair of x's becomes one w plus 5 ones) that join
the next level, and about 5q ones that join that level's run. Exactly, with `B = 12q + r` and the next level
`w^c 00 1^d` (merge):

    1^B 0 w^c 00 1^d R  ->  J_r w^(c + q + al_r) 00 1^(d + 5q + be_r) R

| r | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| junk J_r left in front | `6 4 00 5` | `00 5 6 5` | `6 4` | `00 8 5` | `6 4 4` | (none) | `6 4` | `00 10 00 5` | `4 8 5 5` | `6 4 5` | `00 5` | `6 00 10` |
| al_r | -3 | -3 | -4 | -2 | -2 | 0 | -1 | -5 | -3 | -2 | -2 | -2 |
| be_r | 10 | 10 | 45 | 10 | 10 | 15 | 10 | 35 | 20 | 15 | 25 | 15 |

If the next level starts with the barrier `6 10` (`1^B 0 w 1^10 0 w^c 00 1^d`), the words do not merge but make a
**new level**: `J_r w^(q + al_r + 2) 00 1^(5q + be_r - 5) w^(c-2) 00 1^(d+20)` (seen for r = 1, 3, 5, 7, 9, 11).
The junk J_r is then worked off by the same rules on small numbers (e.g. `00 5 -> 4 11 -> 6 00 10 -> 00 20 -> 4 26
-> 6 4`, the start of a build phase, in which the block on the left grows by 2 and the next block shrinks by 3 per
round). Each of these formulas fits every occurrence in the accelerated run to 10^535 steps (`py/fit.py` on the output
of `py/phases.py`; e.g. 125 occurrences of r = 2, all twelve residues seen with all three tails).

**The emergent map.** One phase turns a level (a, b) into B = b + 15a + 6 ones and then into q ~ B/12 words and 5q
ones on the next level, which then drains to 15(c + q) + d + 5q: a word left on the tape is worth 15 ones, a run of
B ones is worth B/12 words plus 5B/12 ones, so a register grows by about 20/12 = 5/3 per phase, and the remainders
mod 12 (junk J_r, offsets al_r, be_r) steer which small transients follow. It is a multi-register Collatz-like
machine (residues mod 12, growth 5/3), with levels created at barriers and at the far end and merged otherwise.
Example (step 124,994,142): `4 1^8501 0 w^943 00 1^4888 R` (8501 = 12·708 + 5) becomes `w^1651 00 1^8443 R`
(943 + 708 = 1651, 4888 + 5·708 + 15 = 8443) at step 169,344,804.

**Checks.** `py/test_ws.py` (copied from 1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC): the run-word simulator agrees with
a cell-by-cell run at all 185,064 macro configurations of the first 3·10^6 steps. All 30 rebuild starts of the
first 10^9 steps found by `py/phases.py` on the accelerated run are equal to the ones of the direct run (`c/lvis.c`).
The drain and build rules are Lean theorems; the rebuild table was computed here and is
proved since 27 December (section "The rebuild, proved for every size").

**Long run.** The accelerator of the twin machine (`py/ws.py`, `py/cyc.py`, `py/far.py`: exact integers, every cycle
jump proved by a symbolic replay before use) runs this machine unchanged: `far.py ... 240` (four minutes)
reaches **2^6063 steps (about 10^1825) without a halt**, with 136 million macro steps, 62,283 cycle jumps and 4,463
proved cycle rules; the tape is then 18 stack entries (levels) with numbers of about 6,000 bits.

**Lean** (`lean/Macro.lean`, generated by `py/macro.py`; `lean/Chain.lean`; `lean/EdgeCert.lean`, `lean/Edge.lean`):
`drain`, `build`, `build2` (one round each, on the tapes as the symbolic run writes them), `drain_c`, `build_c`,
`build2_c` (on canonical configurations `canon X`), `drain_iter`, `build_iter`, `build2_iter` (n rounds, by induction),
and `halts_iff_left_edge`: a closed tape language with windows of 4 cells (`bbtools.ctl`, checked by `decide`) shows
the machine halts from blank tape exactly when C reads 0 with only blank tape on its left, i.e. **B reads a 0 with
nothing but 0s to its left** (`0^inf B> 0`).

**Halting condition.** Every drain round the head comes to the left end in B reading the cell next to the leftmost
1 (10,215 such visits in 10^9 steps, `c/b0.c`), one cell from the halt: the leftmost cell of P is a 1 and guards it.
A halt needs the prefix P to be broken. No level list does that locally: from a canonical visit, no front of X of up
to 12 cells (then a run or a block) makes the head halt or pass the left end before it returns (`py/fronts.py`).
So a halt needs the head to come back to the left end in a way none of the observed phase changes produces.
Open: whether the shapes of the level list close up (a proof of non-halting would be an invariant grammar of the
level lists with the rules above) - new small-number shapes still appear (927 local shapes in 15,962 phase
changes), so this is not yet a finite system.

## Halting

Only C0 halts; C is entered only from B0 (1LC): halts iff `0 B> 0`. Not seen inside a phase; the phase changes are
where it could happen.

- CTL K = 4..7: the only halting abstract configurations have blank tape left of the head (proved for K = 4 in
  `lean/Edge.lean`: `halts_iff_left_edge`); n-gram CPS 3..7 fails; no invariant mod 2..12. No halt in 3·10^9 steps.

## Notes for later

- With `phase`, `phase_short` (`lean/EndTable.lean`, `lean/ShortEnd.lean`) and `drain`/`build` (`lean/Phases.lean`) a phase is a map on lists, also when the far block
  runs out of words once, and `phase_junk`, `phase_far` (`lean/Junk.lean`) do the same for 36 kinds of junk in front of X. `next_home`
  (`lean/CaseRun.lean`) has 165 kinds without lower limits on the sizes. Next: a set of lists that the phases do not leave. The candidate is "the
  front number is at least 60 or so, with strings of a finite set behind it" (see "A search for a closed set of lists"); a rule for a head that
  goes through any number of short levels in one phase is there, but that search has not finished (see "Levels as steps, and what a halt needs"). Allowing any list behind
  a big N cannot work: some lists halt behind N = 2,373 (see "Lists that halt behind a big front"). What stands behind N has to be restricted: see "Zeros in pairs, and exceptions" for a candidate.
- Find an invariant grammar of the level lists (the junk words J_r and the three tails) closed under the rules; with
  the edge theorem it would prove non-halting.

## The rebuild, proved for every size (27 December 2026)

**Lean, kernel** (`lean/Rebuild.lean`). Take a first level `w^a 00 1^b 0` in front of a level `w^c 00 1^d 0`, and write
`B = 15a + b + 6 = 12q + s` with `s < 12`. From one canonical visit to a later one:

    rebuild          w^a 00 1^b 0 w^c 00 1^d R          ->  J_s w^(c+q-lose) 00 1^(d+5q+gain) R
    rebuild_barrier  w^a 00 1^b 0 6 10 w^c 00 1^d R     ->  J_s w^(q+2-lose) 00 1^(5q+gain-5) 0 w^(c-2) 00 1^(d+20) R

for all a, b, d, every tape R, `q >= 1`, `c >= 2` (barrier: `c >= 4`) and `c + q >= need` (barrier: `q + 2 >= need`).

| s | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| junk J_s | `6 4 00 5` | `00 5 6 5` | `6 4` | `00 5` | `6 4 4` | (none) | `6 4` | `00 10 00 5` | `4 8 5 5` | `00 10` | `00 5` | `00 20` |
| lose | 3 | 3 | 4 | 5 | 2 | 1 | 1 | 5 | 3 | 3 | 2 | 2 |
| gain | 10 | 10 | 45 | 55 | 10 | 25 | 10 | 35 | 20 | 30 | 25 | 15 |
| need | 4 | 4 | 9 | 11 | 2 | 5 | 2 | 7 | 4 | 6 | 5 | 3 |

This is the computed table of 9 December. For s = 3, 5, 9, 11 the entries look different because the end is taken a little
later here, when the head is at the left end in front of the full prefix `P`. The barrier rule, seen before
only for odd s, holds for all twelve s.

**Why it works.** The head sweeps between the middle of the tape and the left end of the words:

1. *Drain*: the a words become 15 ones each and the block of B ones arrives at the left end (`drain_all`).
2. *Opening*: one sweep cuts the ones into pieces `x`. The rest `B mod 6` is stored in one of six words at the left end (`openW`, `openB`).
3. *Rounds*: `x x` next to the words becomes one `w`, and five 1s go to the run behind the words (`round1`, `rounds`). A round never
   looks at anything left of the two pieces.
4. *Closing*: when no piece or one piece is left, twelve cases remain, each a run of fixed shape (`close1`).

Each part is one evaluation of a small checked runner for tapes with counts (`lean/SymRun.lean`), which any machine can use:
it steps on cells, crosses `w^n` in one move, and compares the two tapes in one normal form.

**How much of the run this covers** (`c/cover.cpp`, computed). Along the first 10^9 steps every rule that fits is chosen, its result is
predicted, and the direct run is compared with it. Every prediction came true:

| rule | uses | share of the steps |
|---|---|---|
| rebuild | 10 | 7.4% |
| rebuild at a barrier | 2 | 3.2% |
| drain (one word) | 1,945 | 21.1% |
| build (all rounds at once) | 7 | 34.1% |
| no rule fits | 30 stretches | 34.3% |

**What is missing.** The uncovered steps are in the end of a build phase, `w^n 4 w^i 00 1^N` with `i = 0, 1, 2` (next section), and in a rebuild in
front of a level that starts with short junk such as `5 5 00 5`. The junk in front of a level is what keeps the list of cases from
closing: a proof that the machine never halts still needs a finite description of all level lists.

## The end of a build phase, proved for every size (27 December 2026)

A build phase moves words three at a time across the separator `4` or `4 4`, and stops at `w^k sep w^i 00 1^N 0 ...` with `i = 0, 1, 2`.
Then the N ones are rebuilt in place, with the words `w^k` still on their left.

**Lean, kernel** (`lean/Ends.lean`, tables found by `py/ends.py`). Write `N = 6(u+1) + r`, `r < 6`. All 36 combinations of separator, i and r are
covered (`all_cases`), for every u, for k above a small limit, and for every tape behind:

- `build_end` (23 combinations): in front of a level `w^c 00 1^d`, the ones turn into words by the same rounds as in a rebuild, and
  the result is `w^(k') J w^(c+j+const) 00 1^(d+5j+const)`, where j is about N/12.
- `build_end_barrier`: the same 23 combinations in front of a barrier `6 10`, where a new level of about N/12 words is made.
- `build_end_direct` (13 combinations): the head is back at the left end after one sweep, and the ones stand there as pieces `x`:
  `w^(k') J x^m w^(c-1) 00 1^(d+5)`, with m about N/6.

The junk J, for an even and an odd number of pieces, or "then x^m" for a direct case (the constants are in the tables of the Lean file):

Separator `4`:

| words i | r = 0 | r = 1 | r = 2 | r = 3 | r = 4 | r = 5 |
|---|---|---|---|---|---|---|
| 0 | `00 15 6` then x^m | `00 15 00` then x^m | `00 15` / `00 15 00 10` | `00 10` / `00 5` | `00 15 4` then x^m | `4 00 5 00 5` / `00 5 6 10` |
| 1 | `4 6 11` / `4 00 5 00 5` | `00 10 6` then x^m | `00 10 00` then x^m | `00 10` / `00 10 00 10` | `00 5` / `4 4 00 5` | `00 10 4` then x^m |
| 2 | `00 5 4` then x^m | `4 00 5` / `4 6 11` | `00 5 6` then x^m | `00 5 00` then x^m | `00 5` / `00 5 00 10` | `4 4 00 5` / `4 00 8 5` |

Separator `4 4`:

| words i | r = 0 | r = 1 | r = 2 | r = 3 | r = 4 | r = 5 |
|---|---|---|---|---|---|---|
| 0 | `00 15` / `00 15 6 00 5` | `00 15 00 10` then x^m | `00 18` / `00 18 00 5` | `00 13 5` / `00 5` | `00 15 6 4` / `00 15 00 5` | (none) / `00 15` |
| 1 | (none) / `00 10` | `00 10` / `00 10 6 00 5` | `00 10 00 10` then x^m | `00 13` / `00 13 00 5` | `00 8 5` / `4 5` | `00 10 6 4` / `00 10 00 5` |
| 2 | `00 5 6 4` / `00 5 00 5` | (none) / `00 5` | `00 5` / `00 5 6 00 5` | `00 5 00 10` then x^m | `00 8` / `00 8 00 5` | `9` then x^m |

**What it covers** (`c/cover.cpp`, first 10^9 steps, computed): these rules fit once there and raise the coverage only from 65.7% to 67.3%.
The guess of the section above, that the end of the build phase is most of what is missing, was wrong. In the long uncovered stretches the block
behind the N ones does not start with words or a barrier, but with short junk such as `00 10`, `6 15 6` or `5 5 00 5`, mostly a different one each time.
The same junk stops the rebuild rule. So the next thing to prove is not another phase. It is one statement about how the sweep to the right
acts on whatever stands behind the ones, separate from what happens on the left.

## Fourteen rules on two lists of numbers (27 December 2026)

Write `[a, b, c, ...]` for the tape `1^a 0 1^b 0 1^c 0 ...`. Cut the tape at the head into two such lists, nearest block first. Then the
whole machine is fourteen rules on the two lists (`lean/Lists.lean`, `next`). `l+k` adds k to the first number of l, and an empty list counts as 0.

| state | the number read | rule |
|---|---|---|
| A, right list | a+1 | the block moves to the left list: `A l, (a+1) r` to `A 1 (l+a), r` |
| | 0, then 0 | `A l, 0 0 r` to `C l+1, r+1` |
| | 0, then b+1 | `A l, 0 (b+1) r` to `E l+1, 0 b r` |
| C, left list | 0 | **halt** |
| | 1 | `E l, r+2` |
| | 2 | `C l, r+3` |
| | 3 | `E l+2, 0 (r+1)` |
| | 4 | `A l+1, 1 (r+2)` |
| | 5 | `E l+1, 0 0 0 (r+2)` |
| | 6 | `E l+1, 0 0 0 0 0 (r+1)` |
| | m+7 | `C (m+1) l, 4 (r+1)` |
| E, left list | 0 | `A l+1, r` |
| | 1 | `A l+1, r+1` |
| | 2 | `E l+1, 0 0 r` |
| | m+3 | `A (m+1) l, 1 r` |

In the rows for C and E, l is what stands behind the number read.

**Lean, kernel** (`lean/Lists.lean`, 1 s):

- `next_reach`: every rule is a run of the machine, for all lists. `halts_iff`: the machine halts from blank tape **exactly when** the rules,
  started from two empty lists, reach state C with a left list that is empty or starts with 0.
- `cross`: in A the head carries **any** list of blocks to its left side as they are, `A 1 l, ks r` to `A 1 (reverse ks) l, r`, as long as no block of
  ks is 0. So the sweep to the right does not depend on what stands behind the ones. It only looks for the first two zeros in a row.
- `turn0`, `turn1`: the turn there. Two empty blocks: `A 1 l, 0 0 r` to `C l, r+4`. One: `A 1 (a+2) l, 0 (b+1) r` to `C (a+1) l, 4 b r`.
- `crossC`: on the way back C cuts a block of any size into fives, `C (m+1+6(q+1)) l, r` to `C (m+1) l, 4 5^q (r+1)`.
- `sweep0`, `sweep1`: these put together, from E over any list of blocks and back.

This is the statement that the section above asked for. The cases in `Rebuild.lean` and `Ends.lean` by what stands behind the ones came from
fixing the list `ks` in advance.

**Checks** (computed): `py/lists.py` compares the rules with the machine cell by cell, 6,000 rules from blank tape and 6,000 random pairs of lists,
halts included. `c/lists.cpp` runs on the lists alone: the first 10^9 steps are 124,863,691 rules (0.9 s) and the first 10^11 steps are
12,498,455,352 rules (88 s), about 8 steps per rule. In 99.98% of the turns to 10^11 the way back is exactly 3 rules long, so nearly all the work is
one short pattern repeated.

**What it does not do.** The rules describe the machine completely, but they do not decide it: they only restate the halting question
in smaller terms. The percentage of steps covered (67% above) is still the right measure for the *large* rules, those that jump over a whole phase.

**The twin.** `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC` has the same table in a mirror, so the rules hold for it too; only its start is different.

## No halt in 10^100000 steps, and the phases on lists (27 December 2026)

**The fast run** (`lean/Fast.lean`, kernel). The lists of the section above are stored as runs `(size, count)`. When the same tape comes back
with only its large numbers changed, the driver replaces those numbers by variables, replays the round once with the variables in place, and checks
that it only adds a constant to each. Then it makes K rounds at once (`leap_sound`), with the exact number of machine steps in closed form. How a
round is found is not trusted; the replay is what is proved. One such step covers every phase, so no phase rule and no table is needed.

| theorem | steps without a halt | checked by |
|---|---|---|
| `runs_kernel` (`lean/FastRun.lean`) | 10^6 | kernel alone, 30 s |
| `runs_native` (`lean/FastRun.lean`) | 10^120 | `native_decide`, 10 s |
| `runs_long` (`lean/FastLong.lean`) | **10^100000** | `native_decide` with compiled code (`lean/check_big.sh`), 34 minutes |

Digits grow in proportion to the rules used: 10^7 rules and jumps give 2^4278 steps, 10^8 give 2^42356. The time grows a little faster, because the
numbers get long (1.5 minutes for 10^8, 4 minutes for 2 · 10^8, 34 minutes for 8 · 10^8). The prototype `py/fastrun.py` shows what the rounds are:
to numbers of 2,000 binary digits, 14,287 jumps use only ten different round lengths, and three of them (16, 71 and 122 rules) make up 91%.
The earlier run (`py/far.py`, 2^6063 steps) was a computation; this bound is a theorem.

**The phases on lists** (`lean/Phases.lean`, kernel). The same phases as rules for any list behind them. A list `lev s c r` is words with separators
`4 ... 4` of any lengths, c words at the far end, then `0 0 r`:

- `pass`: one pass out and back over the whole list takes a word off its far end, and the block behind gets five 1s.
- `visit`: three passes are one visit of the left end, **for any number of separators**: the near end gets two words, the far end loses three, and the
  block behind grows by 15. `visit_one`: with a single block of words it loses one. `drain` and `build` repeat them.
- `cut_ones`: coming back over words, the head cuts a block of 6(q+1) + m + 2 ones into q + 1 fives, for any lists on both sides. This is the opening of a rebuild.
- `rounds`: each pass turns two fives into one more word and adds 5 to the block behind, for any lists on both sides.

The rules `drain_c`, `build_c` and `build2_c` of `lean/Chain.lean` are the cases with no separator, `4` and `4 4`. The closings, where a rebuild or
a build phase ends and the remainders decide, are not rewritten: they are still the tables of `lean/Rebuild.lean` and `lean/Ends.lean`.

## Every ending, for any list behind (27 December 2026)

The endings of a rebuild and of a build phase were tables in `lean/Rebuild.lean` and `lean/Ends.lean`, each for a few fixed tapes behind the ones. On lists
they are one calculation (`lean/Endings.lean`, `lean/EndTable.lean`, kernel).

**What stands far to the right only counts.** `Far X M` says that one pass of the head over the list `X n` leaves `X (n+1)` behind, for n < M. Every list of
words with any separators is of this kind (`far_lev`): a pass takes a word off its far end and adds 5 to the block after it. So everything that
decides what comes next happens on the few numbers to the left of X, and X only has to say how many passes it allows.

**One evaluation is a theorem** (`ending`). `play` calculates with these few numbers. Blocks and rows whose size varies stand in it as `6(2j+3) + c`,
`5j + c`, `6^k`, `6^(2j)`, `6^j` and `5^(2j+2)`. Every move is proved for all j and k and all X.

**The table** (`rows`, 168 rows, written by `py/endings.py`): seven fronts (a rebuild, or the end of a build phase with separator `4` or `4 4` and 0, 1 or 2 words
left), with and without a barrier `6 10` in front of X, and the twelve remainders of N mod 12. For the rebuild it gives the twelve junk words J_r known before.

**Every block size at once** (`phase`): for N ≥ 72, K ≥ 4 words in front of the separator, and any X that allows N/12 + 14 passes, the visit

    front 0 0 N X_0          or          front 0 0 N 6 10 X_0

is followed by the visit that a row of the table gives, after at most N/12 + 14 passes over X. `phase_lev` is the case where X is a list of words with any
separators and at least N/12 + 14 words at its far end.

Compared with the older tables, the list behind no longer has to be `w^c 00`, and the `4 4` and barrier cases are treated in the same way.
**Not covered**: N < 72, fewer than 4 words in front of the separator, a list X whose far block is too short for all the passes, and other junk than `6 10` at the
front of X. The last two are where new small-number shapes come from, so this is not yet a closed system and says nothing about halting.

## A far block that runs out of words (27 December 2026)

`phase` needs a list X that allows all its passes. A list of words with separators allows as many passes as there are words at its far end.
`lean/Short.lean`, `lean/ShortTable.lean` and `lean/ShortEnd.lean` (kernel) say what the passes after the last word do, for a far end

    6^K  sep  0 0 N  X_0          or          6^K  sep  0 0 N 6 10  X_0          with sep = 4 or 4 4

**A pass over the far end is a calculation of its own.** The head comes with some number y + 2 on its left and goes back with y + 1, whatever y is and
whatever stands behind it (`Step`). Words and separators in front of the far end do not change this (`Step.over`, `Step.words`). So the evaluation of
`lean/Endings.lean` is used again, now with a left end that stays open and the unknown number written as `y + c`.

**After at most 4 passes plain words stand there again** (`short`): for K ≥ 6 and N ≥ 72, in each of the 48 cases (two separators, barrier or not, N mod 12)
the far end becomes words, at least K − 6 of them, and then two empty blocks or X itself. The last separator is used up and the ones N turn into words or
pieces, which stand behind the two empty blocks. The table is written by `py/short.py`. Over X_0 there are at most N/12 + 14 passes in this time.

**Lists keep counting** (`far_short`): with C words behind the last separator and m + 1 in front of it, the list allows C passes, then n ≤ 4 of the new
kind, and then T more for every T ≤ m − 5 that X allows. `phase_short` puts this into the endings: a phase with N ones needs C + m ≥ N/12 + 19 words on both
sides of the last separator together, and no longer N/12 + 14 words at the far end alone.

**Not covered**: lists that need two separators in one phase (what stands behind the empty blocks after the first is not of the form N or N 6 10 any more),
separators of three or more fours (by calculation the same happens for three and four fours in all but one of the twelve remainders), N < 72, and other junk
than `6 10` in front of X. This is no closed system yet and says nothing about halting.

## Junk behind the ones (27 December 2026)

`phase` knew the next visit when X or `6 10 X` stands behind the N ones. In the run short lists of small numbers, the junk, stand there as well.

**Which junk occurs** (`py/junkruns.py`, computed). The accelerated run to numbers of 6,000 bits has 20,304 phase starts with 91 different kinds of junk.
A kind is a few fixed numbers, then perhaps a row of m pieces `5`, where only the parity of m matters, and then the next block of words or the end of the tape.

**The next visit for 36 kinds**, no junk and `6 10` in front of a short block among them (`lean/Junk1.lean` to `lean/Junk4.lean`, `lean/Junk.lean`, kernel; tables written by `py/junk.py`, 84 rows for each kind):

| what stands behind the N ones | kinds | theorem |
|---|---|---|
| junk, with or without a row of m pieces, then `6^C 0 0 D R` with C ≥ 3 | 15 | `phase_junk` |
| junk, with or without a row of m pieces, then one of the ends of the tape | 18 | `phase_junk` |
| `4`, `6 4` or `6 0 0 5`, then a list X that allows N/12 + 16 passes | 3 | `phase_far` |

This holds for all N ≥ 126, the same seven fronts with K ≥ 4 words, every m of the right parity above a small limit, and every C, D and R.

**Why the block behind may be short here.** After junk a pass does not go through to the far end. It turns at the first two empty blocks, so the rounds
over the N ones run in front of the next block of words: each round adds a word to this block and 5 to the number D behind it. No word is taken
from anywhere, and nothing behind D is touched. So C = 3 words are enough, and R is any list. In `lean/Endings.lean` this is one move for all rounds (`loopW`);
a second variable stands for the pieces in the junk.

**How much of the run this covers** (computed): 18,757 of the 20,304 phase starts, 92%. Without junk and with the barrier `6 10` alone it was at most 8,529, 42%.
The first 3,326 phase starts (1,000 bits) give 93%. These numbers count phase starts, not steps.

**Not covered**: the remaining 8%. The largest group has `4` in front of a row of pieces, 674 of the 1,546: there the calculation stops because
the next visit depends on which of two numbers is larger. The next one has `4`, `6 4` or `6 0 0 5` in front of a block that is too short for N/12 + 16
passes (243). The rest is rarer junk such as `6 5^m 10`. The junk that a row leaves behind is not always one of the 36
kinds, so this is no closed system and says nothing about halting.

**Check** (computed): 6,384 cases, two random choices of the variables for every row of all the tables with junk and of `phase`, agree with the rules
on lists applied one by one.

## Sizes compared by case splits (27 December 2026)

For the junk above the calculation used one or two variables and stopped where the next visit depends on which of two numbers is larger. Now it asks and
goes on in every case (`lean/Cases.lean`, kernel).

**How.** A length or a number is a sum over any number of variables. When a move needs to know more, `stp` returns a question: is a variable 0, what is
its remainder, or which of two variables is larger. `split` puts in each answer (for the last one, x = y + z or y = x + z + 1), and `tree` continues with
all of them until the head is back at the left end. `next_visit` proves that one of the leaves is the next visit, for all values of the variables. So
one evaluation settles all sizes at once and no lower limits have to be found by hand.

**What was evaluated** (`lean/CaseTable.lean`, `lean/CaseRun.lean`: `kinds_ok`, `next_home`, compiled code): 165 kinds of junk with 84 rows each, seven fronts times
twelve remainders of N. 156 kinds close in all rows and nine in some of them, 13,504 rows together. They hold for all N ≥ 18, K ≥ 3 words in front, and
rows of any length above two or three in the junk. The list has the kinds that the accelerated run to 6,000 bits shows, except five: one closes in
no row, and four, seen six times together, take too long.

**How much of the run this covers** (computed with `py/caserows.py`, with the real sizes): 20,090 of the 20,304 phase starts, 98.9%; before it was 92%.
In 196 more the row is proved, but the head passes over the list behind the number y, and `next_home` then asks that this list allows the passes. For those
that has not been shown. The other 18 are not in the table. These numbers count phase starts, not steps.

**Check** (computed): two random choices of the variables for each of the 13,504 rows agree with the rules on lists applied one by one.

**Not shown**: the kinds are those of one run, and the leaves of the rows are not compared with the table, so this is no closed system and says nothing about
halting.

## A search for a closed set of lists (27 December 2026)

If all lists at the starts of the phases lie in a set that a phase cannot leave, the machine never halts. This section is about the search for such a set. All of
it is computed, nothing here is proved, and no closed set was found.

**Halts exist nearby.** The prefix `0 0 0 6 4 5` alone does not protect the machine. Of 4,000,000 random lists of up to ten entries from 4, 5, 6, 10, 15 and `0 0`, 625 led to a
halt within six visits, and in 617 of them the last visit started from `6 4 0 0 b` with b ≤ 26 (550 times b = 8). So a small front is the danger. A front
number of 45 is still too small: `0 0 45 0 0 5^15 10 6^3 0 0 D 6 15 6 0 0 5` halts after nine visits for D = 22, 34, 46, …, with a front `6 4 0 0 8 5` just before it.

**Fixed windows do not close** (up to 12 million states). When a list is described by the neighbours of each entry, the head runs into false halts with windows
of 3 and the set is still growing with windows of 4 to 8.

**Strings between two big numbers.** In the 20,304 phase starts of the run 143 strings stand between N and the next long row, and new ones keep coming. They grow because a phase
with `4 4` in front and N ≡ 0 or 6 (mod 12) turns `0 0 y …` into `0 0 10 5^m (y+5) …` without reading on (the residues are shifted by one or two when words stand behind the
`4 4`). But that phase ends without words in front, and in all the samples the phase after it used up the whole string. So the strings stay short, and their number may be finite.

**A big front seems to be enough.** With a front number N ≥ 60 and the shapes of the run behind it (`c/shape_list.txt`), sizes small or large at random, none of 270,721 lists halted
(65 million visits, `c/bigfront.cpp`). 200,000 walks through the case splits, with up to 20 sizes set to agree exactly, found one halt, the one with 45 above (`py/walks.py`).

**The exhaustive search** (`c/closure.cpp`) takes this as the condition: N ≥ 150, K ≥ 3 words in front, and behind N any sequence of strings from a set S with
numbers ≥ 18 between them. It answers every question about sizes in every way and adds the new strings to S. From one string of the run it reaches 13 fronts and 385 strings, and no halt.
It does not close: when several levels have only a few words, one phase reads through one level after the other, without a bound, and the list on the left of the head grows.
When the sizes are forgotten already at the first number behind N, a false halt appears.
The next step is a rule for such a pass through any number of short levels, or a lower bound for the words of the inner levels.

**Checks**: the moves and case splits of the search agree with the rules on lists applied one by one in 61,823 random comparisons (`c/closure_test.cpp`), those of
`c/runs.h` in 1,135,725 visits, 29 of them halts (`c/runs_test.cpp`), and those of `py/tails.py` in 12,000.

## Any list behind the front (27 December 2026)

The search above keeps the strings of the run behind the front number N. These tests drop that and put any list there. They are computed on random lists
(`c/anylist.cpp`), nothing here is proved.

**Random lists behind N ≥ 100 do not halt.** (This was first read as "N ≥ 100 is enough for any list". That is false: see "Lists that halt behind a big front".) With the fixed prefix, N between 100 and 299 and up to twelve random pieces behind it (numbers below 16, rows of 6, rows of 5, `0 0`),
none of 300,000 lists halted within 100,000 rules. With N from 24 a few do, for example `0 0 0 6 4 5 0 0 51 6 1 0 0 6^10 4` after 5,163 rules. One list with N = 80 also halted.

**Five words hide the list behind them.** Put I words `6` in front of a random list Y and let the head make one pass from the left. For I = 5, 6 and 7 all 60,000,000 passes ended the same way:
the head comes back in state E, the number on its left has grown by 1, and `0 0 0` stands in front of the words. For I ≤ 4 there are exceptions (27 in 20,000,000 for I = 4).
A pass eats one word in most cases, sometimes two or three, rarely four or five.

**After a few passes Y is settled.** In all the traces looked at, at most about four passes turned the front of Y into `0 0 D R`, sometimes with a short separator such as `4` before it. From then on each pass takes one word,
adds 5 to D and leaves R alone, as in the proved `build` rounds.

**Why this is not a proof yet.** The natural next step is a finite check in which the unseen list may answer each visit in any way (state E or C, any growth). Such a check stays finite for one to four words,
but it also allows a list that eats all the words, by giving the same bad answer again and again. Real lists did not do that in the tests. So a proof needs a bound on what a real list can eat:
what a list looks like after it has answered must be remembered. With such a bound the closed set could be "a short front, a long row of words, and anything behind it".

## Levels as steps, and what a halt needs (27 December 2026)

The search in "A search for a closed set of lists" could not follow a head that runs through any number of short levels. This one can, but it has not finished, so there is
still no closed set. All of this section is computed, nothing is proved.

**The rule for levels** (`c/levels.cpp`). When the list on the left of the head gets long, its lower part is put aside with the state that called, and the upper part goes on as a state of its
own. When the head needs the lower part, that state returns, and every return is joined with every caller. So one state stands for any number of levels. The strings behind the head become a graph that
remembers the last few tokens, instead of a growing list of strings. Lists, sizes and strings are all cut to finitely many kinds, so the number of states is finite. It is still large.

**Longest runs**, with N ≥ 150 and at least 3 words in front, or none:

| left entries kept | tokens kept | moves | open places | result |
|---|---|---|---|---|
| 9 | 2 | 1.35·10^9 | 217,526 | no halt, stopped without memory |
| 8 | 2 | 1.65·10^9 | 223,372 | reports halts, not traced |
| 8 | 3 | 1.65·10^9 | 294,738 | reports halts, not traced |

**The halts traced are false.** They come from shorter runs with coarser settings. For a reported halt the program prints the states that led to it, and `c/trail_test.cpp` runs the real rules from each of them with random sizes and strings. The whole states before
some step did not halt in 20,000 to 100,000 tries, or only a few times, and those after it halted often or always. That step shows what the search forgot. So far this was: that a row was long, the difference N − 5w for w words
in front of a number N, the remainder of N mod 5, small sizes, and what stands more than six entries to the left of the head.

**What a halt needs** (`c/last_visits.cpp`, `py/last_visits.py`). 756,540 random runs from a front number N ≥ 150, with a random list behind it, were followed to their next big front number or for 25 visits; none halted.
193 random runs from small fronts did halt. The starts of their last visits, up to and with the second number behind `0 0`, were compared with the 4.5 million starts seen behind a big front number:

| visits before the halt | different starts, up to the first number | also behind a big front | up to the second number | also behind a big front |
|---|---|---|---|---|
| 1 | 6 | 1 | 17 | 0 |
| 2 | 8 | 0 | 87 | 0 |
| 3 | 13 | 3 | 25 | 2 |
| 4 | 5 | 3 | 6 | 4 |

The one shared start is `6 4 0 0 8`. Behind a big front it was followed by `5 5` in all 3,595 different lists, and before a halt by a single `5` in 135 of 136. The usual starts two visits before a halt are
`6 4 6 6 0 0 35` and `6 6 6 4 6 0 0 15`, and neither was seen behind a big front.

**Next.** Show that a visit never leads from the starts behind a big front to `6 4 6 6 0 0 35`, `6 6 6 4 6 0 0 15` or `6 4 0 0 8 5` with one 5. The remainders of the block numbers mod 5 take part in this: small block
numbers behind a big front were mostly 0 or 3 mod 5. This is a smaller goal than a full closed set, but the starts three and more visits before a halt do overlap, so longer beginnings are needed there.

**Checks.** The moves and case splits are those of `c/closure.cpp`, which were compared with the rules. With N ≥ 18 instead of 150 the program does find halts. The new parts (calls, returns, the graph) have no
test of their own yet: the direct test is to run real lists out of a finished set, and no set has finished.

## Lists that halt behind a big front (27 December 2026)

The two sections above leave open whether a big front number N alone keeps the machine from halting. It does not. Everything here is computed (`c/bigfront_halts.cpp`), nothing is proved.

**Halts behind a big N.** These lists behind the fixed prefix and N halt, by the fourteen rules and by the machine itself, cell by cell:

| N | Y | rules | steps |
|---|---|---|---|
| 201 | `(8 0 4)^28 5 7 2 5 6 1` | 46,381 | 430,733 |
| 401 | `(6 5 1)^39` | 68,034 | 652,273 |
| 559 | `(6 5 1)^58 0 0 0 8 4 6` | 158,546 | 1,446,365 |
| 1281 | `(8 0 4)^118 13` | 646,310 | 5,797,771 |
| 2373 | `(8 0 4)^209 0 4 0 5` | 1,741,909 | 15,848,939 |

With about N/12 to N/7 repeats and a short random tail, about 2 to 3 in 10,000 such lists halt, with no sign that a larger N makes it rarer (N up to 2,400 was tried). So "a visit never leads from a big front number to
the lists seen before a halt" is false when any list may stand behind N, and no bound on the words that Y eats can rescue it.

**What goes wrong.** The big number is split over many levels. Behind N = 327, the list `(6 5 1)^45 9 3 0 2` leads to a visit that starts `0 0 5 6 0 0 18 5 5 0 0 10 (6 0 0 5)^11`: the front number is 18, and the rest of N is spread
over the levels behind it. A front that small can halt.

**Which lists do this.** Y = u^k was tried for all 1,463 patterns u of up to three entries between 0 and 10 and all 2,401 patterns of four entries from 0, 4, 5, 6, 8, 10, 15, with 40 pairs of N and k each. Only
two patterns ever left a next front (15 for each word, plus the first large number) below N/2: `6 5 1` and `8 0 4`.

**The run stays away from them.** In 10^10 rules from blank tape (53,422 visits) neither `6 5 1` nor `8 0 4` occurs at a visit, not even once. Nor do the entries 1, 2, 3 and 7. Of 45,284 lists built from long rows of the short pieces
that the machine writes (`6 0 0 5`, `0 0 10`, `4 5 5`, `6 10` and twelve more) none halted, none left a next front below N/2, and none wrote an entry 1, 2, 3 or 7 at the first visit.

**How much a list can eat.** With an endless row of words in front, no list found by hill climbing or by choosing its entries when they are read ate more than p + 9 words in p passes, or 2p + 3. How long a list stays
unsettled has no fixed limit: `0 1^m 0` takes about m passes. So the bound asked for above may well hold, but it does not give what was wanted from it.

**The numbers alone do not decide it.** `(8 0 4)` uses only numbers that occur in the run. What the run never has is its single zero. The next section takes the zeros into account.

## Zeros in pairs, and exceptions (27 December 2026)

Computed (`c/exceptions.cpp`), nothing is proved. In 5·10^9 rules from blank tape (42,023 visits), the zeros behind the front come in pairs at every visit, and every other number is at least 4. Call a list behind N *regular*
if it is like that, and count an *exception* for each run of zeros of another length and for each number 1, 2 or 3. All three halting patterns are full of exceptions: the first sweep of the head turns `(6 5 1)^k` into `(0 0 5 0 5)^k`
by itself, and `(8 0 4)^k` has one single zero in each repeat.

**Three things measured:**

1. *Without exceptions the front grows.* Random regular lists behind N ≥ 1000 left a next front (15 for each word, plus the first large number) of at least 1.15 N. Behind N from 250 to 400 the smallest was 0.7 N in 2.3 million lists
   `u^k`, with u any of the patterns of up to four pieces and random ones of six, where the pieces are `0 0` and the numbers 4 to 13. None halted.
2. *An exception costs a fixed amount.* Behind N ≥ 600, each repeat of `0 0 5 0 5` lowers the smallest next front by about 15, the value of one word: 1.17 N with none, 0.74 N with 20, 0.25 N with 40.
3. *A visit adds at most one.* In 4.4 million visits from regular lists and from lists with up to 12 exceptions the number of exceptions went up by one 159 times, never by more, and it often went down. The new exception is a single zero right behind
   the number at the end of the row of words, as in `0 0 80 0 5`.

**What would follow.** If N' ≥ 1.1 N − 15 d − c and d' ≤ d + 1 hold for the front N and the number d of exceptions at every visit, with a fixed c, then from a large enough front the front grows geometrically and d only by one at a time, so the machine never
halts, and the twin 1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC does not either. This allows any regular list, so no closed set of strings is needed.

**What has been tried for a proof.** One pass over an endless row of words with any regular list behind it, as a finite graph in which the unread part may be any regular list. All graphs so far (up to 2.9 million states) still contain runs that take words without end.
Those runs forget entries that the head wrote and read them again as something else. In directed searches for the hungriest list no list took more than p + 9 words in p passes, so the graphs are too coarse and the bound may still be true.

A second kind of graph keeps the whole left side: each number on the left is a call that returns when the number is used up, so only the right side is ever forgotten. It asks a smaller question: how much can one big number D on
the left lose before the head comes to it in state C, with a regular list on the right? An exception that is read costs a fixed amount, one that is written gives it back, and a linear program looks for amounts that bound the loss.
Computed, the program was not checked against real runs:

| pieces of the right list that are known | numbers told apart | result |
|---|---|---|
| 1 | up to 6 | a loop loses 2 and uses no exception |
| 2 | up to 6, 9 or 12 | the same loop |
| 3 | up to 6 | the same loop |
| 3 | up to 7 | a loop loses 1, writes one run of four zeros and reads no exception |
| 3 | up to 9 | a loop loses 6, writes one run of four zeros and reads no exception |
| 4 | up to 6 | not decided, out of memory (5.5 GB) |

(A piece is a number with the zeros in front of it.) No choice of amounts can bound such a loop, so none of the decided graphs proves the bound. The loops need not be real: they read a forgotten list again as any regular list. In directed searches a regular list never took more than 3 such
returns to D. More pieces make the graph about ten times larger each. A proof probably needs a quantity that depends on the whole right list, not on its first few pieces.

## Pages

- [`pages/holdouts/1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/explainer.html`](../../pages/holdouts/1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/explainer.html)
- [`pages/holdouts/1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/proof-status.html`](../../pages/holdouts/1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/lean/check.sh
holdouts/1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/lean/check_junk.sh   # the tables with junk, 5 minutes
holdouts/1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/lean/check_cases.sh  # the kinds with case splits, 2 minutes
holdouts/1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/lean/check_big.sh    # 10^100000 steps, 34 minutes
cd holdouts/1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/py
python3 macro.py | diff - ../lean/Macro.lean
g++ -O3 -o /tmp/cover ../c/cover.cpp && /tmp/cover 1000000000 20    # how much the proved rules cover, 8 s
python3 test_ws.py 1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA 3e6       # ws.Sim against a cell-by-cell run
python3 far.py 1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA 240           # the accelerated run, 4 minutes
python3 visits.py 240 | python3 phases.py > /tmp/ph.txt && python3 fit.py /tmp/ph.txt   # the phase map
python3 lists.py                                                       # the rules on lists against the machine, 3 s
g++ -O2 -std=c++17 -o /tmp/lists ../c/lists.cpp && /tmp/lists 1e9      # the run on lists alone, 1 s
python3 fastrun.py 2000 60                                             # the fast run in Python, 20 s
python3 endings.py | diff - ../lean/EndTable.lean                       # the table of all endings, 1 s
python3 short.py | diff - ../lean/ShortTable.lean                         # the table of the short far block, 1 s
python3 junk.py /tmp/junk && diff /tmp/junk ../lean | grep -v '^Only'      # the tables with junk, 2 s (mkdir /tmp/junk first)
python3 junkruns.py 1000                                               # which junk occurs in the run, 11 s
python3 caserows.py table | diff - ../lean/CaseTable.lean                # the kinds with case splits, 1 s
python3 caserows.py check                                              # their rows against the rules on lists, 5 minutes of processor time
python3 caserows.py runs 6000                                          # how much of the run they cover, 2 minutes
python3 tails.py 12000                                                 # visits with an unread end against the rules on lists, 35 s
python3 walks.py 1 60 12 3000                                          # random walks through the case splits, 1 minute
(cd ../c && g++ -O2 -o /tmp/ct closure_test.cpp && /tmp/ct 60000)      # the moves of the exhaustive search, 6 s; the others have their usage on top
g++ -O2 -o /tmp/anylist ../c/anylist.cpp && /tmp/anylist row 1 500000    # what a random list answers behind 1 to 7 words, 8 s
for s in 1 2 3; do /tmp/anylist far $s 100000 100 100000; done         # random lists behind a front number from 100, 3 minutes
g++ -O3 -o /tmp/bfh ../c/bigfront_halts.cpp && /tmp/bfh check           # five lists that halt behind a big front, 1 s
/tmp/bfh search 7 100 400 900; /tmp/bfh written 7 100 200 800; /tmp/bfh units 7 300; /tmp/bfh blank 10000000000   # 100 s, 100 s, 4 minutes, 4 minutes
g++ -O3 -o /tmp/exc ../c/exceptions.cpp && /tmp/exc few 1 50 1000 && /tmp/exc many 1 50 600 && /tmp/exc units 1 50 4   # what exceptions cost
python3 ends.py                                                        # the tables of Ends.lean, 9 s
(cd ../c && g++ -O3 -o /tmp/lev levels.cpp && echo '0 0 10 6 0 0 5 $' | PROV=1 /tmp/lev 150 3 40 1000 0 2 9 6)   # levels as steps, 40 s, does not finish
(cd ../c && g++ -O3 -o /tmp/lv last_visits.cpp) && (cd /tmp && for s in 1 2 3 4; do ./lv 48 2 $s; done) && python3 last_visits.py /tmp/gh?   # starts before a halt, 4 minutes
python3 fronts.py 12                                                   # no short front breaks the prefix
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC`](../1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
