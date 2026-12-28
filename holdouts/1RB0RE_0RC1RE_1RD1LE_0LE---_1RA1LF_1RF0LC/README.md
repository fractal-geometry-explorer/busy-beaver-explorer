# 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC

bbchallenge id 18046. Decoded (9 December 2026): a binary counter whose digits are domain walls (00 = 1, 11 = 0) in the 10
background. Each visit to the left end is one increment; the gap behind a digit shrinks by one each time it goes from 0 to 1, so
walls drift together and annihilate or form 000 pairs that add a new low digit. It halts only if three 00 walls meet with no gaps.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 0RC | 1RE |
| C | 1RD | 1LE |
| D | 0LE | --- |
| E | 1RA | 1LF |
| F | 1RF | 0LC |

## What it does

The tape is `0101...` broken by about a dozen walls (`00` or `11`). Step 83,090,812, F at the left end:

    F>0 11 (01)^2426 (10)^1439 (01)^206 00 (10)^1894 (01)^50 00 (10)^1330 (01)^266 (10)^543 (01)^474 (10)^606 11 (01)^308 000

E and A flip whole domains (`lean/Rules.lean`, kernel): `E> (01)^n -> (10)^n E>`, `A> (10)^n -> (01)^n A>`. The
walls move a little each sweep. Their number stays at 12 to 14 (every 300th sample, steps 2.45e8 to 3e8, 41k to 48k
cells) while the domains grow. The decode below explains both: the walls are the digits of a binary counter, so
their number grows only like the logarithm of the time, and the domain lengths are the counter's gaps.

## Decode (9 December 2026): a binary counter of domain walls

**Representation.** Call a *visit* the moment F stands on the 0 at the left end of the tape. At every visit the
tape is the word

    F> 0 1 (10)^a0 s1 (10)^a1 s2 (10)^a2 ... sn (10)^an 0^inf

where each `s_i` is one extra cell in the `10` background: `s_i = 0` makes a wall `00`, `s_i = 1` a wall `11`.
Read a wall `0` as the bit 1 and a wall `1` as the bit 0, least significant bit on the left. A visit is one
increment of this binary number. The head runs right in E/A across the leading walls `0` and turns at the first
wall `1`; on the way back (E/F/C) it rewrites everything it crossed. The gaps `a_i` are the domain lengths.

**Macro rules of one visit** (exact; the first two proved in Lean, all checked against the machine):

| what the right sweep meets | what the visit does | steps |
|---|---|---|
| walls `0` with gaps >= 1, then a wall `1` with gap `c+1` | passed walls become `1`, the wall `1` becomes `0`, its gap becomes `c`; `a0 += 2` | `6 S + 16` |
| a wall `0` directly followed by a wall `1` (`[0] 0 [1]`) | both walls vanish, the gaps on their two sides add up; `a0 += 2` | `6 S + 16` |
| two walls `0` with no gap (`[0] 0 [0]`, cells `000`), returned over normally | `a [0] 0 [0] b -> (a-1) [1] 2 [0] b`; the return switches to *D-mode* | `+19` |
| the same pair returned over in D-mode | `a [0] 0 [0] b -> (a+b)`; the return switches back to normal | `+3` |
| the end of the tape (every wall is `0`: overflow) | a new wall `1` at the far end, `an -> an [1] 1`; return in D-mode | `+7` |
| D-mode reaching the left end | a new least significant bit: `a0 -> 0 [0] (a0+1)` instead of `a0 + 2` | |

`S` is the sum of the gaps in front of the wall where the head turns (`a0` included). In D-mode the left sweep
reads the tape in the other phase: `E> 1` with `1 0` on its left goes through `C0` and `D0` (`el_dpair`, Lean).

**What it does in plain words.** A binary counter whose digits are domain walls. Each time a digit goes from 0
to 1 the gap behind it shrinks by one, so neighbouring walls drift together (the lower digit twice as fast) and
then either annihilate (`[0] 0 [1]`) or form a `000` pair, which on the next carry turns into a gap-2 pair and
sends a D-mode return that adds a new least significant digit at the left end. Overflow adds a digit at the right
end. So the number of walls grows like the logarithm of the time (10 walls at 10^4 visits, 29 at 10^10, 493 at
10^150) and the domains grow linearly in the number of visits; the step count grows like the square of the number
of visits (`t ~ 0.67 v^2`).

**Where a halt can come from.** The only halting transition is D1, and D is entered only from C on a 0 (C from
B on a 0 moving right, or from F moving left, in which case D reads the 0 F just wrote). So the machine halts
exactly when the right sweep meets `A> 0 0 0 1`, i.e. four 0s in a row followed by a 1, with E on the first:
three walls `0` with no gaps, `[0] 0 [0] 0 [0]`. In the word dynamics this needs a precursor `[1] 1 [0] 0 [0]`:
a `000` pair forms (a wall `1` with gap 1 in front of a wall `0` turns) at a moment when the gap in front of it
is exactly 1. When the pair at walls `j, j+1` forms, the gap `a_(j-1)` in front of it has to be 1.

**Long run.** `c/wsim.c` (the word rules) reproduces the direct simulation at every one of the 23,920 visits up to
3*10^8 steps (word and step count). `py/accel.py` jumps over pure counting stretches in closed form (bigints) and
agrees with `wsim` at 10^3, 10^6, 10^8 and 10^10 visits (6.68*10^19 steps). It ran to 10^150 visits, 5.57*10^299
steps, and on to 10^600 visits, 6.27*10^1199 steps (25 minutes): no precursor, no pattern outside the rule table. About 16,500 `000` pairs formed by 10^600 visits (about 27 per
decade of visits);
the smallest gap in front of one (beyond the first wall) was 17, at visit 337.

**Odds.** Per `000` pair the chance of a halt is the chance that the gap in front is exactly 1. For young walls
that gap is of the order of the visit count; the near misses come from old walls at the far end of the counter,
whose gaps were frozen early (29,573 at visit 10^37, 786,881 at 2.7*10^31; the smallest values of
`a_(k-1) - 2 a_k` at the top at 10^150 visits are 466,977 and 698,914). Summing 2/gap over the pairs formed after
10^10 visits gives 7*10^-5. Heuristic `p_ever ~ 10^-4`; the run already covers everything a halt hunt could reach.

## Lean

`lean/Macro.lean` (kernel only, no `native_decide`):

- `visit`: for every `a0`, list of gaps `m_i + 1`, `c` and rest `R`,
  `F> 0 1 (10)^a0 [0] (10)^(m1+1) ... [0] (10)^(mk+1) [1] (10)^(c+1) R` reaches
  `F> 0 1 (10)^(a0+2) [1] (10)^(m1+1) ... [1] (10)^(mk+1) [0] (10)^c R` in `6 (a0 + sum (m_i+1)) + 16` steps
  (two blank cells on the left are used up).
- `visit_annihilate`: the same with `[0] [1] (10)^(c+1)` at the turn: both walls vanish, gaps merge.
- built from `round` (induction over the list of walls passed), `Turn`, `turn_one`, `turn_annihilate`, `pass`,
  `el_pair` (`cross_l`), `el_ones`, with `e_cross` of `lean/Rules.lean`; `el_dpair` is the left sweep in D-mode.

`lean/Visit.lean` (kernel; axioms propext, Quot.sound; 27 December 2026) proves **the whole rule table**:

- the right sweep passes any list of walls `0` with gaps (`It.one`) and `000` pairs (`It.pair`, passed as
  `E> 0 0 0 1 -> 1 1 1 0 E>`), and turns at a wall `1`, at `[0] [1]` (annihilation) or at the blank end (overflow);
- the return mode is just the state at a 1: E (normal) or F (D-mode). Ten short runs (`rfl`) and the crossings give
  the four return steps: a wall in either mode (`ret_one_E`, `ret_one_F`), a pair in D-mode (back to normal, the gaps
  merge: `ret_pair_F`), a pair in normal mode with gap at least 2 in front (to D-mode, `a [0] 0 [0] b -> (a-1) [1] 2 [0]
  b`: `ret_pair_E`), a pair right before a wall `1` (gap at least 1 in front, the head turns at the wall at once and
  returns over the pair to D-mode: `ret_pt`); the overflow returns in D-mode (`ret_overflow`), and a D-mode return adds a new lowest wall at
  the left end (`end_D`, `visit_F`);
- `visit_word_E`, `visit_word_F`: the visit as a rule on wall words, for any walls, gaps and turn; `wstep` is the
  resulting map on `(a0, walls)` (trailing empty walls dropped), `wstep_sound` its proof;
- `never_halts_of_wIter`: **the machine never halts if `wstep` can be applied for ever from `w0 = (0, [0]2 [1]1)`**,
  the word at step 38 (`reach_w0`); `first_visits`: the first 300 visits by `decide`.

`wstep` is undefined only on a pair returned in normal mode with gap 1 in front (the precursor of a halt), on three
walls `0` with no gaps, and on words that do not occur. `py/word_twin.py` (trusted) checks the map against the machine
on 13,920 random wall words (word and step count, all equal) and iterates it 200,000 visits from `w0` (3.3·10^10 steps,
always defined). The converse is in `lean/Total.lean` (below); not in Lean: any invariant on the gaps.

`lean/Kin.lean` (kernel; axioms propext, Quot.sound) carries this over to the two holdouts with the same table and other
start states, by the renaming lemma `halts_rename` of the library: `never_halts_from` (any start state, any reached visit
word), `never_halts_180268_of_wIter` for `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` (start E of this table, first visit
word `wE = (0, [0]4 [1]1)` at step 71) and `never_halts_C_of_wIter` for `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`
(start C, `wC = (0, [0]1 [1]1)` at step 26); `first_visits_E`, `first_visits_C`: 300 visits each by `decide`. From both
words `py/word_twin.py` iterates the map 200,000 visits (2.8·10^10 and 2.6·10^10 steps), always defined; the start E run
needs the `ret_pt` case at its 17th visit.


### The parity law (27 December 2026; observed)

On the words the machine reaches, the gap after wall `i` has the parity of the two walls around it,
`g_i = s_i + s_(i+1) (mod 2)`, and the lowest gap `a0` is always even. A place where this fails is a *defect*. Under the
law, the gap in front of a pair returned in normal mode is odd, so at least 1, and the map is defined there. That is
exactly the place where a halt has to start. `py/parity_law.py` follows the map for 200,000 visits from each of the three
starts of the table (A, and E and C of `lean/Kin.lean`):

| start | words with no defect | front gaps at pairs | even ones | defect episodes | episodes with a pair inside |
|---|---|---|---|---|---|
| A | 198,684 | 23 values, from 15 to 54,465 | 0 | 43 | 3 |
| E | 196,526 | 23 values, from 9 to 25,377 | 0 | 45 | 5 |
| C | 1,302 (one lasting defect near the high end) | 30 values, from 1 to 50,845 | 0 | 11 | 1 |

Defects come in short episodes, mostly 7, 15, 31, ..., 2^k - 1 visits long: a pair or an overflow creates one, and it
heals when the carry of the counter reaches it. From random defect-free words the law is not kept (even front gaps
come up, and 36 of 400 such words reach an undefined word within 3,000 visits), so it is a property of the reachable
words, not of the map. A proof of non-halting along these lines needs to describe the defect episodes: where a pair or
an overflow puts a defect, and that no pair returns in normal mode next to it before it heals.

## Status

Open. Decoded: a binary counter of domain walls (above). Halting needs three walls `00` in a row, which needs the
coincidence above; none in the model run to 6.27*10^1199 steps. Kernel: the counting and annihilation visits for
all parameters, the crossing rules, the halting configurations, no halt in 10^4 steps (10^7 native). CTL
(K = 2..5) and NGramCPS (widths 2-8, -H, -U) fail.

## For later

Done (27 December): every visit is in Lean, and the machine never halts if the word map `wstep` is defined for
ever (`lean/Visit.lean`), and the same for the two relatives with this table (`lean/Kin.lean`). Also done: the converse, with a map
for every word (`lean/Total.lean`). Next: the defect episodes of the parity law above. A non-halting proof needs an invariant on the gaps at the moment a `000` pair forms; the gaps
there look like frozen arithmetic of the early run, not like random numbers, so a proof is not hopeless.

## Reproduce

```sh
./tmrun 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC 300000000 at F L 1000000 | awk 'NR%300==0'
. /etc/profile.d/lean.sh && holdouts/1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC/lean/check.sh
D=holdouts/1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC
gcc -O2 -o word $D/c/word.c && ./word 300000000 > words.txt    # the word at every visit, direct simulation
gcc -O2 -o wsim $D/c/wsim.c && ./wsim 23921 1 1 > wsim.txt     # the same words from the macro rules
./wsim 10000000000                                             # 10^10 visits, 6.68e19 steps
python3 $D/py/accel.py check 1000 1000000 100000000            # compare with wsim
python3 $D/py/total_twin.py                                    # the map of lean/Total.lean on 60,000 random words
python3 $D/py/accel.py run 150                                 # 10^150 visits, 5.57e299 steps, ~10 s
python3 $D/py/accel.py run 600                                 # 10^600 visits, 6.27e1199 steps, ~25 min
```

## Deep exact run

No halt in the first 5.10x10^18 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 4 cells ran
from blank tape to step 5,108,939,772,420,755,088. It is exact, and at this block size it agrees with the
direct simulator after 2,000,015,467 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Halting is the map coming to a stop (27 December 2026)

`wstep` of `lean/Visit.lean` is undefined on some words from which the machine goes on, so it gave only one direction. `lean/Total.lean` (kernel; axioms
propext, Classical.choice, Quot.sound) treats every word whose walls `1` have a gap behind them; the visits keep this property (`Good`).

`sweep ws` says how the head comes back to the gap in front of the walls `ws`. The cases, first match first (`m, b, c, g >= 0`; `ws` is the rest):

| walls ahead | what follows |
|---|---|
| none left, or only walls `[0]0` (five 0s or more) | mode F, a new wall `[1]1` |
| `[1]c+1` | mode E, the gap in front gains 1, the wall becomes `[0]c` |
| `[0]m+1` then `ws` | by the mode in which `ws` returns: E: mode E, gain 1, wall `[1]m+d`; F: mode F, wall `[1]m+1+d`; C with `m = 0`: still C, wall `[1]d+1`; C with `m > 0`: mode F, `[1]m [1]2 [0]d` |
| `[0]0 [1]c+1` | mode E, both walls vanish, gain `c+2` |
| `[0]0 [0]b+1` then `ws` | by the mode of `ws`: E: mode C; F: mode E, the pair vanishes; C: mode E, gain `b+1`, then `[1]2 [0]d` |
| `[0]0 [0]0 [1]c+1` | mode C, then `[0]c` |
| `[0]0 [0]0 [0]g+1`, or `[0]0 [0]0 [0]0 [1]` | **halt**: exactly four 0s, then a 1 |
| `[0]0 [0]0 [0]0 [0]g` (five 0s or more) | mode F, a new wall `[1]1`, then `[0]g` |

Here `d` is the gain that `ws` reports. The new mode C is the return right after a `000` pair met in normal mode, before it is known what stands to the left of the pair. At the left end the
modes give: E: `a0 + 1 + d`; F: `0 [0]a0+1+d`; C: `0 [0]a0 [1]2 [0]d`. `vstep` is one visit.

- `sweep_does`: the table, for every good word. `vstep_lands`: one visit follows `vstep`, and where `vstep` stops the machine halts.
- `halts_iff_start`: **this machine halts from blank tape if and only if `vstep`, iterated from `w0`, stops at some visit.**
- `halts_iff_180268`, `halts_iff_C`: the same for `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` (from `wE`) and `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` (from `wC`).

`py/total_twin.py` (trusted) compares the map with the machine on 60,000 random words, cell by cell: all equal, 2,564 of them halts.

## The walls in a tree: no halt in 10^20000 steps (28 December 2026)

The run of the next section goes over all walls at every event. At 10^2000 steps there are 3,320 walls, so its cost grows like the cube of the number of digits. `lean/WallTree.lean` (kernel) proves a run that leaves most walls alone.

- **Carries wait.** The walls are the leaves of a balanced tree. Each node keeps the carries that its walls have not done yet, the number of carries they can take, and their value as binary digits. All visits up to the next event are
  one addition at the root.
- **A deep event is mostly a carry.** An event stands behind a front part of walls `0` with a gap. The return over that part is one ordinary carry for all of its walls but the last (`ret_E`, `ret_F`). So it is one more waiting
  carry, and the event costs about as many operations as the tree is deep (21 levels for 33,218 walls).

`tree_ok`: if this run counts `B` steps, the machine does not halt in its first `B` steps. The words are those of the map `vstep`.

| machine | 10^20000 steps, `native_decide` | moves |
|---|---|---|
| `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` | `no_halt_long`, `lean/FarLong.lean` | 1,776,879 |
| `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` | `no_halt_long_180268`, `lean/FarLongE.lean` | 1,779,907 |
| `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` | `no_halt_long_C`, `lean/FarLongC.lean` | 1,774,725 |

Each run takes about seven minutes (`lean/check_far_long.sh`, or with one file name; not part of `check.sh`). At 10^2000 steps the new run makes exactly the 173,143 moves of the older one, in 11 seconds instead of seven minutes. It does
not decide the machines. The method fits other counters whose digits move against each other and meet only now and then.

## A fast run in Lean: every wall at every event (27 December 2026)

**The program (`lean/Count.lean`).** Between two events (an annihilation, a `000` pair, an overflow) the word is a plain binary counter. `bk m ws` is the word
after `m` counting visits: the carry `m` enters the first wall, half of it goes on to the next, and a gap loses one for each time its wall turns from `1` to
`0`. `maxm ws` is the number of visits before the next event, found from the gaps in one pass. A move (`mstep`) makes all `maxm ws` visits at once, or one
visit of any kind (`wfast`, the map `wstep` in one pass) if there are none. One move in two is an event, so the cost of a run does not depend on the
number of visits: 10^1000 visits are 173,143 moves.

**Proved (kernel).** `bk_ok`: the word `bk m ws` is reached in at least `6 m (a0 + m - 1)` steps, whenever the gaps suffice (`bok`), and they do for every m up to `maxm ws` (`maxm_ok`). `wfast_ok`: `wfast` agrees
with `wstep`. `mrun_ok`, `far_ok`: if `k` moves are defined and the counted steps reach `B`, the machine does not halt in its first `B` steps. The start
is any visit word that is reached, so the theorem serves all three machines with this table; `runs_rename` (`lean/Far.lean`) renames the states.

| machine | 10^20 steps, kernel (`lean/Far.lean`) |
|---|---|
| `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` | `no_halt_kernel`, 1,269 moves |
| `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` | `no_halt_kernel_180268`, 1,307 moves |
| `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` | `no_halt_kernel_C`, 1,513 moves |

With compiled code this program reached 10^2000 steps in about seven minutes for each machine (173,143, 175,083 and 176,023 moves); the files `FarLong*.lean` now use the tree above instead. In these runs the map is defined at every visit,
so the words from which a halt could start do not occur. About 3,320 walls stand at 10^2000 steps. This goes past the Python run of `py/accel.py` (6.27*10^1199 steps), which stays as a
second program.

## Pages

- [`pages/holdouts/1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC/explainer.html`](../../pages/holdouts/1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC/explainer.html)
- [`pages/holdouts/1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC/proof-status.html`](../../pages/holdouts/1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`](../1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/README.md): rename A→E, B→F, C→A, D→B, E→C, F→D; it is this table started in state C
- [`1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD`](../1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F; it is this table started in state E

<!-- end of related machines -->
