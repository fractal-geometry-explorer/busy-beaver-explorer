# 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE

bbchallenge id 131953. One of the six-state holdouts whose halting from blank tape is open. Family: **clock and word map (block grows by 2, the word is rewritten by 2^k excursions)** (with the four other clock machines of this batch).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 0LC | 0RE |
| C | 1LE | 1LD |
| D | 0LE | --- |
| E | 1LF | 0LC |
| F | 1RA | 1LE |

## What it does

At every visit of the left end in state E the tape is `E>0 1^L 0 W`: a block of L ones and a word W of short
blocks. One step earlier the head was in state F on the first 1, one cell to the right: write `J(k, W)` for
`F>1 1^(3+2k-1) 0 W`.

**The clock.** `0 0 J(k, W)` reaches `J(k+1, W')` two cells to the left, where `W' = P^(2^k)(W)` for one fixed map
`P` on words. One application of P (a *P-step*) is one trip of the head into the word and back:
`L 0^3 1 B> W` → `L F> 1^3 0 W'`. The tick `k` is: the sweep (`0 0 F> 1^(3+2k) 0` → `1 0^(4+2k) 1 B>`),
one P-step, the ticks `0, ..., k-1` (each eats two of the zeros the sweep left), and the merge (`1 0 F>1` → `F>1 1 1`).
Its step count is `E + 12·2^k − 2`, E the total cost of the 2^k P-steps. Proved in Lean for every k and every word, whenever the 2^k P-steps all come back.

**The word.** P counts down: the front of the word is a gadget of period 8, followed by a binary counter in the
4-cell digits `1 0 1 0` (0) and `1 1 1 0` (1), least significant first, that P^8 decreases by one. A phase ends
when the counter has run out (the front reads `1 0 0` or `1 1 0`).

**Phases.** A phase ends when a P-step does not come back (the front of the word has run out): the head goes left
over the unfinished recursion, the block is dissolved into the word, and a new phase starts from a short block.
Phases of the exact accelerated run with blocks of 9 or more:

| starts at step | block | last tick at step | block | ticks |
|---|---|---|---|---|
| 1,445 | 1^1 | 2,985 | 1^13 | 7 |
| 4,154 | 1^1 | 11,188 | 1^13 | 7 |
| 31,418 | 1^1 | 143,586 | 1^25 | 13 |
| 198,015 | 1^1 | 8,071,467 | 1^37 | 19 |
| 11,970,070 | 1^1 | 451,987,952 | 1^49 | 25 |
| 669,385,415 | 1^1 | 258,411,079,219 | 1^67 | 34 |
| 385,756,391,164 | 1^1 | 2.827·10^12 | 1^67 | 34 |
| 4.033·10^12 | 1^1 | 1.387·10^15 | 1^91 | 46 |
| 2.071·10^15 | 1^1 | 1.387·10^18 | 1^111 | 56 |
| 2.740·10^18 | 1^1 | 3.693·10^22 | 1^139 | 70 |
| 7.299·10^22 | 1^1 | 1.731·10^26 | 1^163 | 82 |
| 3.420·10^26 | 1^1 | 8.851·10^30 | 1^193 | 97 |
| 1.749·10^31 | 1^1 | 4.396·10^39 | 1^253 | 127 |
| 8.689·10^39 | 1^1 | 3.787·10^49 | 1^319 | 160 |
| 7.485·10^49 | 1^1 | 6.361·10^56 | 1^367 | 184 |
| 1.257·10^57 | 1^1 | 1.084·10^67 | 1^435 | 218 |
| 2.103·10^67 | 1^1 | 1.541·10^82 | 1^535 | 268 |
| 2.990·10^82 | 1^1 | 7.227·10^103 | 1^679 | 340 |

The run was followed to 2.363·10^194 steps (30 phases; block 1^1279 at the last visit followed): no halt.

**What a phase does to the word** (exact accelerated run, every phase to 10^60 steps). At almost every phase end
from step 2,985 on the next phase starts with a word of |W| + L + 2 cells (L the last block; exceptions +3, +4 and
+14), keeping only a short tail (2 to 29 cells) of the old word. Over a phase the word changes at its front (cells
1, 5, 9, … of the counter) and in a group of cells near its end. No simple rule for the phase-to-phase map was found,
so non-halting does not yet reduce to a short statement.

**Halting.** The only halting transition is D on 1, and D is entered only from C on 1 (1LD): the machine halts exactly when C reads a 1 whose left neighbour is a 1, `1 C>1`. A normal tick cannot halt (it is proved to reach its end), so a halt can only come
at a phase end. Open: a closed form for P^(2^k) on the words that occur, what a phase end builds, and whether one
ever halts.

## Status

Open.

- Lean, kernel (`lean/Clock.lean`): `tick` (the clock for every k and every word, for each tick whose 2^k P-steps all come back, with the exact step count),
  `tick_left_end`; from `lean/Rules.lean` (`rule_sweep`, `rule_merge`, written by
  `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/gen_clock.py` with `bbtools.symtm.prove`).
- Lean, kernel (`lean/Letters.lean`): the letter laws of the call view (section "Letters and calls" below): a B-call into the letter `1 0 1^(2j−1) 0` passes 2^(j−1) B-calls, for every j and every word.
- Lean, kernel (`lean/Sweeps.lean`): the sweep rules of the self-loops.
- Lean, kernel (`lean/HaltPred.lean`, written by `python3 ../1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/py/halt_pred.py 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE 1 2 3`):
  every configuration that halts after exactly 1, 2 or 3 more steps; `halt_iff_1`: the machine halts one step later exactly from `1 C>1`.
- Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in
  10,000,000 by `native_decide`.
- Trusted computation: `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py` (the tick done at once, P computed by running the machine
  and memoized) gives the same time, block and word as `tools/c/tmrun.c` at every visit of the left end in the
  first 2·10^10 steps (`tmcheck`), and follows the run through 30 phases to 2.363·10^194 steps without a halt.
- ngramcps (widths 2–6), `bbtools.ctl` and `bbtools.invariants` (earlier batch runs): nothing.

## Scripts

- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE tmcheck 2e10` — compare with `tmrun` at every visit (a few minutes).
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE run 1000` — the phases up to 10^1000 steps.
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/cycles.py MACHINE KA LOG10` — `clock.py` with doubling over
  the cycles between two ticks with k = KA (used for 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA--- and
  1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---); `MACHINE KA check STEPS` compares it with `clock.py`.
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/gen_clock.py 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` — writes `lean/Rules.lean` and `lean/Clock.lean`.

## Next steps

Describe P^(2^k) on the words of the run in closed form (the word holds a counter that P counts down), accelerate a
phase end, and read off the map from one phase to the next.

## Pages

- [`pages/holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/explainer.html`](../../pages/holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/explainer.html)
- [`pages/holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/proof-status.html`](../../pages/holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/lean/check.sh
holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/lean/check_long.sh     # the long runs of the three machines with compiled code (90 seconds, 8 GB)
./tmrun 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE 20000000000 at E L 1500
python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE tmcheck 2e10
```

## The phase map (9 December 2026)

`lean/PhaseMap.lean` instantiates the generic phase map of `tools/lean/TM/ClockPhase.lean` (kernel only) and proves `halts_iff`, with no hypothesis: the machine halts from blank tape exactly when the orbit `CP.orb spec .A` reaches `halt`. One step of the map goes from one tick start to the next: every tick the zeros on the left allow, then either the stack of a failed tick (theorem `part`: after R < 2^K returning P-steps of tick K the tape left of the head writes R in binary) or the tape past the used zeros, then a checked plain run. Here g = 2 and the stack digit is `0 1`.

- **Runs.** `py/cwmodel.py` (in `holdouts/R02-clock-word/`) matches all 20 visits of `clock.py` with blank left tape to 10^40, and follows the orbit to 10^155 steps: 524 map steps, 27 of them after a failed tick.
- **Classes.** From the failed tick K = 68 on (to K = 509), every stack event has the same word front `110101011111110101011101010101…` and a plain run of 75 (later 71) steps; the low stack digits read are R mod 16 = 3 or 9.
- **Odds.** Re-drawing the low 16 binary digits of R, or all of R, at the first 15 stack events gave no halt in 600 trials. Random word fronts halt often (24% with 8 random cells, 53% with 30), and the real fronts are 1 or 2 cells from a halting 8-cell front at every one of the first 19 stack events. So halting is a question about which fronts P leaves at a failed tick; they repeat exactly, so they are not random.

Tools and the four machines together: [`../R02-clock-word/README.md`](../R02-clock-word/README.md).

## Letters and calls: the view of busycoq PR 48 (14 December 2026)

busycoq PR 48 decides `1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0RE---` by reading the tape as *letters* that pass
*calls* to each other (its `Seg`/`Side`/`Scan`). The same view exists here, with new letters.

**The call.** A *B-call* enters the word in state B on its first cell and returns in state E one cell to the left
(`L b B> R` → `L E> b R'`). One P-step of the clock is two B-calls with 10 steps of its own (`pstep_of_bcalls`).

**The letters.** `D_j^x = 1 x 1^(2j−1) 0` (size j ≥ 1, phase x). A B-call into `D_j^1` is absorbed (the letter
becomes `D_j^0`, 3 steps). A B-call into `D_j^0` passes 2^(j−1) B-calls to the rest of the word and the letter
becomes `D_j^1`. So a letter is a binary digit that passes 2^(j−1) calls for every two it receives: `1010`/`1110`
is the binary digit of the counter described above, `101110`/`111110` passes one call per call, larger letters
multiply. The clock's block `1^(3+2k) 0` is itself the letter `D_(k+1)^1` (`J_eq_Dl`); for j ≥ 2 the letter's call
*is* a tick of the clock (after 3 steps it reaches the end of the sweep of `tick (j−2)`).

- **Lean, kernel** (`lean/Letters.lean`, checked by `check.sh`): `letter_true`, and `letter_false`: for every j and
  every word, if 2^(j−1) B-calls take R to R' with total cost E, then the B-call takes `D_j^0 R` to `D_j^1 R'` in
  exactly E + 11·2^(j−1) − 1 steps. Proved from `tick` for j ≥ 2.
- **The words of the run are letters.** At all 2,463 visits of the left end to 4·10^127 steps, W is a sequence of
  letters (sizes 1 to 7) followed by an end of at most 69 cells, of the form `1101010110101…(001)^m`
  (`py/letters/parse.py` on `py/letters/visits.py`).
- **A word is a mixed-radix counter.** Ignoring overflow, the number of B-calls a word can take before one passes
  beyond its letters would be x + 2·⌊N(R)/2^(j−1)⌋ for D_j^x R. That undercounts by about 3 times; the exact count,
  with overflow, is in the next paragraph.

**Overflow: the exact capacity.** The B-call that passes beyond the last letter does not come back in E but in
**C**. What a letter does with a C depends only on which of its 2^(j−1) sub-calls got it
(`py/letters/tree.py`, and in the run `py/letters/events.py T1 T2`, which lists every call into every letter):

- C on the last sub-call: the letter answers E anyway and becomes `H_j = 1^(2j) 0 1` (for j = 1: `1010` → `1101`).
  `H_j` absorbs one more B-call (`1101` → `1001`), and the next one returns C.
- C on any other sub-call: the letter returns C at once.

Before it returns C, a letter sends a few *cleanup* calls to its right: an E-call (answered F or C) and an A-call
(answered F). So the capacity of a word (B-calls answered E before the first C) is

    N(D_j^x R) = x + 2·⌊N(R)/m⌋ + (2 if N(R) mod m = m − 1 else 0),   m = 2^(j−1),

with N(end) found by running the end region alone (`N2` in `py/letters/cap.py`). This is exact: it equals the B-calls
counted in the plain run for the phases from steps 1,445, 4,154, 31,418, 198,015 and 8,071,467 (`ncheck.py`), and
the number of visits of the left end in a phase is exactly the bit length of N(W) in all 22 phases from step 968 to
10^104 (the clock makes about 2^v B-calls by its v-th visit). So the length of every phase is a closed function of
the letters at its start.

**The cleanup is a third counter.** After the C has passed, the traffic at each letter boundary is `c` = (B→C),
then a word in `f` = (E→F), `a` = (A→F) and `g` = (E→C) (`py/letters/post.py`; `py/letters/sigc.c` logs it for every
boundary of every phase, `py/letters/sigan.py` tabulates it). Only two shapes occur: `c f a^s` and `c (f a g)^r`
or `c (f a g)^r f a`. Give them the values v = 2s − 2, 2r − 1 and 2r. Then every size-1 letter obeys one law, in all
phases to 6.7·10^8 steps and in 300 random words: it passes on v' = ⌊v/2⌋ + 1 and ends as `0101` if v is odd and
`1101` if v is even. With u = v − 2 this is u' = ⌊u/2⌋ with the digit u mod 2 left behind, so a run of size-1 letters
writes out the binary digits of u. A size-2 letter turns the value into a run of `a`s (or, on its overflow sub-call,
into a `(f a g)` word); its result depends on what the right side answers, so its law is a relation, not yet a
formula. The next phase reads these contents as letters again, shifted by a few cells: 70% to 90% of the letter
boundaries survive a phase end (the rest merge or split), and the new front is L + 5 cells built from the block and
stack.

**A fourth counter at the end.** The end of the word is a fixed head (`1001010110101` or `1101010110101`) followed
by `(001)^m`, and m drops by one every phase. When it runs out a refill comes with a longer tail: m = 4 at
2·10^15 and m = 13 at 1.3·10^57 (`py/letters/sigc.c` prints the end of every phase).

**Words that halt.** Letter words are not all safe. Started at a phase start, about one random word in three made
of letters of sizes 1 to 5 (with the run's end) halts within its first phase, for example `3+ 3-` (the letters
`11111110 10111110`); with sizes 1 and 2 only, 1 of 400 did (`2+ 2+ 2+ 2- 2+`). The halts happen at the left
front, left of the word, in the stack rebuild after a C. So a closed shape has to restrict which letters may follow which, and the stack.

**Clean phases cannot halt.** Call a word's answers clean if B-calls come back E or C, E-calls F or C, and A-calls
F. `py/letters/front3.py N` runs the front from a phase start (`E> 0 1 0`) with the word replaced by an oracle that
answers the first n B-calls E and the next one C, and then explores every clean answer to every later call. For
every n below 20,000 (ticks up to 13) every branch reaches the next phase start and none halts. So a halt needs an
unclean answer from the word. All 8 phases of the run from step 968 to 6.7·10^8, started from the exact phase-start
word, are clean. In random words the first unclean answer is always at the end of the word: it accepts the cleanup
`c f a a a` and answers E to a fourth A-call. In the run the right end of the word is a run of `1+` letters, one
`2-` letter and the end; the `1+` letters halve the cleanup value down to 2, the `2-` letter turns it into
`c f a a a`, and the end accepts it. So the invariant to find is arithmetic: the value v at boundary 0 (a function
of the tick and the position in it at the overflow, up to 2^(j+1)) must be halved down to at most 3 before the last
`2-` letter, in every phase.

**The cleanup engine.** Model the right side of a letter by R(k): it answers its first k B-calls E and then C, and
after that answers E-calls F, C, F, C, … and A-calls F. `py/letters/trans.py` runs one letter against R(k) and the
cleanup of value v coming from the left. The value it passes on, τ_{j,c}(v), depends only on the size j and the
class c = k mod 2^(j−1). Each τ_{j,c} has the form v ↦ P·⌊(v + a)/b⌋ + q with P and b powers of 2
(`py/letters/fit.py`, `fit_tables.txt` for j ≤ 6). For example, τ_1(v) = ⌊v/2⌋ + 1 always. Classes 0 and
2^(j−1) − 1 multiply v by about 2^(j−2); the other classes multiply by less, or divide by up to 2^(j−2). With k_i the
exact capacity N(R_i) of the suffix after letter i, the chain v_{i+1} = τ_{j_i, k_i}(v_i) reproduces every measured
cleanup value: in all 8 phases of the run from step 968 to 6.7·10^8 and in 109 clean random words with letters up
to size 4 (`py/letters/chain.py`). The cleanup is therefore a composition of floor-affine maps chosen by the
residues of the same mixed-radix counter that times the phase. The front fits the same scheme: with n the number of B-calls before the C and j the tick
level (2^j ≤ n/2 + 1 < 2^(j+1)), the value at boundary 0 is v0 = τ_{j−1, (n+1) mod 2^(j−2)} applied to the A-form
`c f a a a`, in all 65 test cases with j ≤ 9. So the cleanup is a loop. The left edge feeds `c f a a a` into the
clock block, which acts as a letter of size j − 1. Every letter maps the value on by its τ. In every test the phase was clean
when the end received `c f a a a` again, and its first unclean answer came from the end when it received more. The invariant to find is that this composed map, with classes given by
the counter, fixes `c f a a a` in every phase. That needs τ_{s,c} in closed form for every s; the values
τ_{s,c}(`c f a a a`) for s ≤ 7 show a recursive block structure in the bits of c (`py/letters/f4_table.txt`).

**What this means for a PR 48-style proof.** The normal part (B-calls through letters, the clock) is now proved for
every letter size. What PR 48's proof does not have to handle, and this machine does, is the overflow: the C, E
and A calls, the objects `1101`, `0101`, `011101`, `010101`, … they create, and the stack rebuild at the front.
The next step is a phase engine on letter words: the capacity gives every letter's count, the overflow rule its
state when the C passes, and the cleanup counter its final contents. Then comes a shape of words closed under it
(PR 48's `Good`). The halt can only come from state C reading `1 C>1`, so it lies in the overflow and cleanup part.

Scripts (`py/letters/`): `hub.py B E 8` (the letter cycles), `tree.py WORD...` (one call into a word for each
call type, with every answer of the calls it makes), `visits.py LOG10` and `parse.py`, `cap.py VISITS`,
`ncheck.py T` (B-calls of a phase against N(W)), `pend2.py T1 T2`, `xseq.py T1 T2`, `post.py T1 T2` (crossings
at the letter boundaries during a phase end), `events.py T1 T2` (every call into every letter), and the C loggers
`evc.c STEPS` (call events of every phase) and `sigc.c STEPS [WORD 1]` with `sigan.py` (cleanup values at every
boundary; with a word, one phase from that word), `trans.py` / `fit.py` / `chain.py` (the cleanup engine).

## The same map for the other machines with this table (25 December 2026)

`lean/Starts.lean` (kernel) proves that the phase map of `lean/PhaseMap.lean`, started in another state, decides the other holdouts with this table:

| machine | start state | theorem |
|---|---|---|
| `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | E | `startE_halts_iff` |
| `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | C | `startC_halts_iff` |

## The word is the count, written in blocks (27 December 2026)

Computed, not proved; the full account for the three machines with this table is in
[`../R02-clock-word/README.md`](../R02-clock-word/README.md). Give a block `1 x 1^(2j-1) 0` of the word the weight 2 - j. The failed tick K of
a phase is exactly the sum of the weights, and away from the front the word is the count itself in binary. The run now reaches K = 5,438,
more than 10^1,636 steps, and the far end of the word was followed alone through 2,010 more phase ends: no halt. In 1.9 million made-up words a
phase end halts only if the sum, taken from the far end, falls to 3 or less somewhere. In this run its lowest value in front of the digit part is now 155. So the
machine almost surely never halts, but a proof has to show that the digits of the count never pull the sum down that far.

```sh
python3 holdouts/R02-clock-word/py/farend.py check 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE 25
python3 holdouts/R02-clock-word/py/farend.py orbit 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE 600 words.txt
python3 holdouts/R02-clock-word/py/farend.py digits words.txt
```

## A long proved run (27 December 2026)

Lean now runs this machine, and the other two with this table, far beyond the computed runs: **no halt in the first 2^126,976 steps**
(more than 10^38,223) for each of the three (`native_decide`, 80 seconds and 8 GB for all three, `lean/LongRun.lean`). The kernel alone gives
2^126 steps for this machine (`runs_kernel`).

- `lean/Tokens.lean` (kernel) writes the tape as gaps on the left of the head and blocks of 1s on its right. A block 2c + 1 is a digit: to go
  up by one it calls the word behind it 2^c times (`exit`). So a digit crosses a gap g + 2m at once, if the word behind answers
  2^(c+m) - 2^c calls (`climb`). On blank tape it climbs for as long as the word answers (`climb_inf`).
- When the word stops answering after T < 2^c calls, every binary digit 1 of T leaves one gap on the left (`desc_one`).
- `lean/Runs.lean` (kernel) proves a simulator with these jumps. Its function `ask n s` answers n calls of a word s, or says after
  how many the word fails and in what state. When a call fails inside a digit, the rest of that digit is run on the spot, and the
  question goes on. So one pass over the word is enough for each phase, and the calls are never counted one by one (`ask_ok`).

The runs take 130 to 140 laps, a lap being one stay away from the blank left end. The question stays open: this is a bound, not a proof
that the machine never halts.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---`](../1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---/README.md): rename A→D, B→E, C→A, D→F, E→B, F→C and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---`](../1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---/README.md): rename A→C, B→D, C→E, D→F, E→A, F→B and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->
