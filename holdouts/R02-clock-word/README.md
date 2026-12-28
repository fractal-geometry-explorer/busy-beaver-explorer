# R02: clock and word (15 machines)

Family R02 of [`../FAMILIES.md`](../FAMILIES.md). A block at one end grows by 2, 3 or 4 cells per tick, and tick k
applies one word map P (one trip of the head into the word beside the block) 2^k times. A *phase* lasts while every
trip comes back; it ends when a trip runs off its region, the block is taken apart, and a new phase starts. A halt
can only come at a phase end.

All 15 are open. This folder holds the tools and results of the attack of 21 November 2026.

## Which machines have the clock

12 of the 15 machines run on six tables with the clock, and for all 12 it is now proved in Lean. The other three
(`1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB`, `1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB`,
`1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---`) are counters of another shape and are not treated here.

| table | machine | clock | accelerated run, no halt to |
|---|---|---|---|
| T20 | `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | left end, +2 (before) | 5.79·10^176 (before) |
| T20 | `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | left end, +2 (before) | 2.26·10^98 (cycles done by doubling, `cycles.py`) |
| T20 | `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | right end, +2 (**new**) | **2.72·10^177** (31 phases) |
| T20 | `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | right end, +2 (**new**) | **3.91·10^162** (28 phases) |
| T45 | `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | left end, +2 (before) | 2.36·10^194 (before) |
| T45 | `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | right end, +2 (**new**) | **1.43·10^199** (27 phases) |
| T45 | `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | right end, +2 (**new**) | **3.64·10^202** (30 phases) |
| T14 | `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | right end, +4 (before) | 2.39·10^248 (before) |
| T14 | `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` | right end, +4 (before; simulator **new**) | 6.30·10^79 |
| T14 | `1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---` | right end, +4 (**new**) | 1.30·10^142 |
| T65 | `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | left end, +3 (before) | 2.5·10^57 (cycles done by doubling, `cycles.py`) |
| T88 | `1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB` | left end, +3 (before) | 6.04·10^187 (before) |

("before": proved or run in the machine's own folder earlier.) The six machines marked new share a table with a
machine whose clock was already known, started in another state, mostly in a mirror. `py/clockx.py` finds the
renaming of states (and of left and right) and registers them in the exact accelerated simulator
`holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py`.

- **Checked against plain simulation:** `python3 py/runx.py M tmcheck 2e9` compares time, block and word at every
  visit of the clock end with `tools/c/tmrun.c` for the first 2·10^9 steps: all six agree (113, 90, 124, 132, 56 and
  84 visits). `out/tmcheck.txt`.
- **Lean:** `py/gen_clockx.py` writes, with `gen_clock.py` of the first clock batch, the clock theorem (`tick`, every
  level k, every word, for each tick whose 2^k trips all return, with the exact step count) for five of them
  (`1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` already had its own, in another form): `lean/MirrorMachine.lean`,
  `MirrorRules.lean`, `MirrorClock.lean`, `MirrorBridge.lean` in each machine's folder, checked by its `check.sh`.
- **Runs:** `py/runall.sh M...` (phase lines in `out/run_M.txt`; a run stops at its memory or time limit, no run
  has halted). Each line `phase start T1 L=.. end T2 L=..` is one finished phase.

**T20 round map (4 December 2026).** For table T20 the round view of busycoq PR 48 is now exact. The round map of
`../1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/py/roundmap.py` takes the tape at one round start to the next, with
its step count. Its token rules are proved in Lean for every number of calls. It runs all four T20 machines (the
others with `--start B`, `C` or `E`) with no halt to 10^22,682, 10^26,210, 10^21,241 and 10^24,484 steps. A halt needs
a round whose calls die out before the last V or Q of the word. See that machine's README.

**T20 whole round and potential (4 December 2026).** `lean/Round.lean` of
`1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` proves the whole round for every word whose calls reach every V. Its
consequence `nonhalt_of_rounds` says that the machine never halts if the round map is defined on every round word.
Read the word as a path (V up, K or Q down). The potential σ = m·n/2^height then never falls except by 2^(−height)
at a step down. So the calls cannot die out while Λ(u), the sum of those losses, is below 2. In the run
Λ = 1 + 3.02·2^(−a), with a the number of leading Vs. This is now the open point for all four machines with this
table.

## Why "close the word map alone" does not work as planned

The plan from the regrouping was a regular language of words that P maps into itself, combined with the clock
lemma. But P fails at every phase end (that is what ends a phase), and phases end again and again (27 to 31 times
by 10^200 steps on T20 and T45). So a P-closed language has to contain the failing words, and what happens after a
failure reads the recursion stack left of the word and the word itself. The question is then again one about the
whole tape.

What can be separated is the word's *content*. `py/phase_probe.py` runs one phase from an arbitrary word
(`X>0 1 0 W`, blank to the left), exactly and accelerated. Over all words of up to 4 blocks of lengths 1 to 5
(781 words, `py/halt_words.py`, `out/halt_words_summary.txt`), the phase halts for

| table | machine | phases that halt |
|---|---|---|
| T45 | `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | 328 of 781 |
| T20 | `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | 87 of 781 |
| T20 | `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | 87 of 781 (27 of 400 random words of odd blocks ending `1 1`, the shape the run's words have) |
| T65 | `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | 29 of 781 |
| T14 | `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | 0 of 781; 3 of 2,000 random words with random blocks |
| T88 | `1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB` | **0 of 781, 0 of 2,000 random words** |

So on four tables the words the run builds are special: generic words make a phase end halt. A proof there must
say which words occur, which is the counter arithmetic that defeated the earlier automaton searches.

**T88 is different.** For `1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB` no probe halted: not 2,000 phases from random
words and blocks (`py/rand_probe.py`), not 20,000 P-steps from random words (`py/pstep_probe.py`: every trip
returns or leaves its region in one of five ways), not 3,000 runs from random recursion stacks
`[1 1 1 0^(3c)]* 0^3 1 1 A> W` (`py/stack_probe.py`), not 5,000 phase ends from random stacks, exits and words
(`py/cleanup_probe.py`). From random tapes the machine halts a third of the time, so the protection is in the
block and the stack, not in the word. If "no phase from any word halts" is true, a proof does not need to know the
words at all.

## Invariants that forget the word

`tools/py/satctl_forget.py` searches for such a proof: two automata as in `satctl.py`, but each cell carries an
analysis label (structure, visited word cell, unvisited word cell whose content is unknown), and at any moment the
invariant may replace everything right of the head by "unknown". Its projection is a closed set of the machine's
configurations. Results for T88, started at the visit `E>0 1^4 0` at step 471 with the word unknown:

| sizes (left x right) | result |
|---|---|
| 3x3 to 6x6 | UNSAT |
| 8x4, 10x4, 12x4 | UNSAT (about a minute each) |
| 8x6 | UNSAT (80 minutes) |
| 7x7 | no answer in 2 hours |

and for the half-tape P-step alone (`--left 00011 --wall`): UNSAT to 6x6, 7x7 timed out. For the four tables whose
generic words halt, small sizes are UNSAT as expected (`py/forget_sweep.py`).

At these sizes the search grows by a factor of about 70 per added state, so it was stopped here. The P-step of T88 can itself contain whole inner clocks (the word holds blocks), so the invariant likely needs the
recursion inside the word as well; the next step is to find the five exits and the phase end as rules with an
arbitrary word (Lean, `bbtools.symtm`), which would cut the problem to the trips alone.

## Trips hold clocks, and searches with a derived right automaton (22 Nov)

**Nested clocks.** For T88 a trip into a word that starts `0 1^(4+3k) 0 Z` becomes a second clock. After its first
pass, the tape is the one the sweep of tick k leaves, with the trip's `0 0 0` as the zeros left of the block. If the
2^k nested trips into Z return, the trip reaches the start of tick k+1 of that clock. This is proved in Lean for every
k, Z and the tape to the left (`nest` in `../1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB/lean/Nest.lean`). The clock then
goes on with the same tick theorem. So trips cannot be listed: with words read cell by cell, the prefixes that leave a
trip undecided grow by about 1.7 per cell (129, 2,956 and 70,941 at lengths 10, 16 and 22, `py/trip_tree.py`). The
decided ones return or exit in the same five ways, and none halts.

**Finite-automata reduction with the word unknown** (`far/`). These searches take the start `0^inf E> 1 1 1 1 0 W` for
every word W. A left automaton reads the tape from the far left to the head. For each one, the least right automaton
that makes the configuration set closed is computed, with the head cell included and with an accepting state for every
word. This is stronger than a fixed pair of small automata.

| left automaton | result |
|---|---|
| every DFA with up to 7 states (`far/farsearch.c`, depth first, 684,837 nodes at 7) | none closes |
| position mod 3 and the last k cells, k up to 10 (3,073 states, `far/dfa_window.py` + `far/farcheck.cpp`) | a halt is allowed |
| the last r runs, lengths exact to 4 and then mod 3, r up to 3 | a halt is allowed |
| the trip alone (left wall at the region, `LEFTPRE=00011`), windows up to 10 cells | a halt is allowed |
| the mirror image (automaton on the word side), small windows | a halt is allowed |

The counterexamples the abstraction finds all have the same form. The head walks back over the part of the word it
has already rewritten, and that part has no length bound. The automaton has forgotten what lies at its far end and
allows a tape such as `0 1 1 0 1 1 1 B>0` (B on a 0 with `0 1 1` to its left), which then halts. The real runs never
contain that tape. A working invariant has to summarise the rewritten word, which is made of blocks of three and
nested clocks, and not just a window of it.

## T88: the run reduces to a trip lemma (22 November)

For `1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB` the halting question reduces to a lemma about one trip:
from `0 0 0 1 1 A> W`, the head never halts and never leaves the five region cells in state A, D or F. With
that lemma as a black box, an abstract search of the run from blank tape closes in 395 configurations with no
halt (`py/bbrun.py`, `MODE=blank`). The lemma holds for all 2^30 words of up to 30 cells (`c/pexh.c`). The open
part is proving it for every word. Details, and why the refinements tried so far stop short, are in the
machine's README.

## The phase map in Lean, and odds for four machines (9 December)

For `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` (T45), `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` (T65) and the T14
pair `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` / `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` (the last open ones
of the clock batch whose odds were "not estimated"), the whole run is now one map in Lean.

- **Generic file** `tools/lean/TM/ClockPhase.lean` (namespace `TM.CP`, kernel only). A `Spec` gives the clock of
  a machine: the block states Y and Z, growth g, the block `J(j) = pre 1^(b+g·j) 0`, and the sweep and merge rules.
  - `tick`: the clock theorem for every level, as before.
  - `part`, the stack theorem: if tick K does only R < 2^K P-steps that come back, the tape left of the head is
    `PL ++ stk K R ++ rest`, where `stk` writes R in binary. Each digit is a run of g zeros followed by the fixed
    cells C, so `stk K 0 = 0^(gK) C` and `stk K R = stk i (R−2^i) 0^(g(K−i−1)) C` with i = log2 R.
  - `next`, the phase map from one tick start `l Y> J(j) w` to the next. It does every tick the zeros on the left
    allow, with the P-steps run by a checked runner. Then it jumps to the stack of a failed tick, or past the
    zeros used up, and ends with a plain run to the next tick start (`xrunC`: the checked run with the least fuel
    that suffices, or `forever` if none does). Its outcomes are a tick start, a halt or `forever`; it never fails
    (`next_ne_fail`: the P-steps it needs exist because the failing tick and R are taken least).
  - `halts_iff`, with no hypothesis: the machine halts from blank tape if and only if the orbit `orb` reaches
    `halt`.
- **Instances**, each `lean/PhaseMap.lean` in the machine's folder, checked by its `check.sh`:
  - T45: g = 2, C = `0 1`.
  - T65: g = 3, C = `0 1 0`.
  - T14: g = 4, C = `1 0 0 0`, through the mirror bridge.
  - The twin also needs `lean/StdRules.lean` (its sweep and merge in the standard shape), written by `py/gen_stdrules.py`.
- **The same map in Python**, `py/cwmodel.py`. Its tick starts with blank tape on the left are exactly the visits
  of the accelerated simulator `clock.py`, in order: T45 20 of 20 to 10^40, 98843 to 6.7·10^26, the twin to
  6.6·10^26, T65 14 to 5.3·10^10 (`check`). `deep` follows the orbit: T45 to 10^155 (524 map steps, 27 failed
  ticks), 98843 to 10^245 (1,164 steps, 15 failed ticks), the twin to 10^80 (491 steps, 12 failed ticks).
- **Classes.** Most steps of the map are short "zeros" steps: mini-clocks on the zeros of a stack, which use up the
  stack and recode it. They read at most about 40 cells. A step after a failed tick (a stack event) reads only the
  low binary digits of R (about 4 to 43 cells of stack) and the front of the word (about 8 cells, `py/cwreach.py`).
  The fronts at the failed ticks fall into a few classes (`py/cwfronts.py`):
  - T45: from K = 68 on, every stack event so far has the same front, `110101011111110101011101010101…`, and a
    plain run of 75 (later 71) steps.
  - T65: the stack events alternate between a front `1010…` and a front `1111…0…`.
- **Odds** (`py/cwodds.py`). Halting at a stack event never depended on the stack. Re-drawing the low 16 digits of
  R, or all of R, gave no halt in any trial: T45 600, T65 1,800, each T14 machine 400. The word front is what
  matters.
  - Random fronts halt often at T45 (24% with 8 random cells, 53% with 30) and at T65 (3%, 6%).
  - The real fronts are 1 or 2 cells from a halting 8-cell front at T45, and 3 cells at T65 (the `1111…` class
    of T65 has no halting front at all).
  - At T14 no front halts, not even 30 random cells (0 of 200 for each machine), so the stack events of T14 look
    safe. A halt there needs something the map has not shown yet.
  - So the open question is a word question: which fronts can P leave at a failed tick. The fronts are far from
    random, since they repeat exactly. The halting chance is small for this reason, not because it was measured.

## One map per table: 13 machines (25 December 2026)

`CP.halts_iff` holds for every start state, so one instance decides every machine with the table, in any state and in
a mirror. `tools/lean/TM/SameTable.lean` has the two transfers (`halts_rename`, `halts_mirror`), and `lean/Starts.lean`
in the folder of the table's first machine states the result for each of the others. All 13 open machines on these
four tables now have a halts-iff with no hypothesis (4 had one before).

| table | machine | start state | theorem |
|---|---|---|---|
| T45 | `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | A | `halts_iff` |
| T45 | `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | E | `startE_halts_iff` |
| T45 | `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | C | `startC_halts_iff` |
| T65 | `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | A | `halts_iff` |
| T65 | `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` | B | `startB_halts_iff` |
| T14 | `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | A | `halts_iff` |
| T14 | `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` | F | `startF_halts_iff` |
| T14 | `1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---` | B | `startB_halts_iff` |
| T14 | `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` | D | `startD_halts_iff` |
| T20 | `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | A | `halts_iff` |
| T20 | `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | B | `startB_halts_iff` |
| T20 | `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | C | `startC_halts_iff` |
| T20 | `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | E | `startE_halts_iff` |

- **Two machines are new to the family.** `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` was described as two binary counters on one tick, and
  `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` as a two-way list of numbers. Both run the clock. `clockx.py` registers them, and the
  accelerated simulator agrees with `tools/c/tmrun.c` at all visits of the clock end in 2·10^9 steps (66 and 40).
- **The map against the plain run.** `py/orbitcheck.py MACHINE STEPS` checks that every tick start of the map occurs, in
  order, in the plain run. All nine machines without an earlier proof pass for 6·10^6 steps.
- **T14: one language for all four.** The words of the P-steps on the runs of `1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---`
  (25,558) and `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` (8,109) all lie in L1 of `automata/README.md`, like those of the pair.
- **T45: close words.** For `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` and
  `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---`, 360 redrawn stacks each gave no halt, but 33 to 150 of the 256 first
  8 cells of the word would halt at each of the first 12 failed ticks, and the real ones are 1 or 2 cells away.

## The word is the count, written in blocks (T45, 27 December 2026)

For the three machines of table T45. The word right of the clock is a row of blocks `D_j^x = 1 x 1^(2j-1) 0` (size j, phase x) and a
short end. N is the number of trips (B-calls) the word can still answer, given exactly by the capacity formula in the README of
`1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`. A phase ends at the tick K that uses N up. Nothing in this section is proved; all of it is computed.

- **A phase in milliseconds.** `py/farend.py` gets the word at a phase end from the word at its start without doing the trips: a block
  only passes calls on, and a suffix is looked at only when some other call, or the call that overflows it, arrives. It gives the same K, R and next
  tick start as `cwmodel.py` at every failed tick where both were run (`check`). Runs from blank tape, no halt:

  | machine | failed tick reached | steps, more than | shortest reserve there | phase ends forecast after it |
  |---|---|---|---|---|
  | `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | K = 5,438 | 10^1,636 | 155 bits | 2,010 |
  | `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | K = 24,365 | 10^7,334 | 1,698 bits | 8,428 |
  | `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | K = 10,400 | 10^3,130 | 920 bits | 3,676 |

- **The size law.** At every phase start computed (from K = 23, 25 to 27 per machine) K is exactly the sum of 2 - j over the blocks, and
  N has K + 2 binary digits. A block of size 1 adds a digit, size 2 adds none, a larger block takes digits away.
- **The digit law.** Away from the front only two pieces occur: `D_1^1` (cells `1110`) and `D_2^0 D_1^0` (cells `101110 1010`). Read as the
  binary digits 1 and 0 they are the digits of N + 2 for that part of the word: the formula gives N + 2 to 2(N + 2) + 1 and to 2(N + 2).
- **The end.** In all 12,104 forecast phase ends of the last two machines the word ends in `1x01010110101` (x = 0 or 1), copies of
  `0101011101001`, and m copies of `001`, up to a cut-off last copy. Each phase takes one `001` away. When none is left the end eats a digit or
  so and starts again with a new m (up to 22). Only then do the top digits of N change.
- **The forecast.** The last 230 cells at one phase start fix about the first 40 cells at the next (`forecast`: right at each of the 48 phases
  first tried), and what happens near the end does not depend on the front. So `c/farend.cpp follow` carries the end alone through the
  number of phase ends in the last column. This assumes that the front sends one of the two usual clean-ups (`c f a a` or `c f a a a`), which held at
  the phases compared, apart from a few cells next to the cut that were right again some phases later. No phase end halts, and none of the 464, 1,255 and 529 different starts (told apart by
  the leading 26 digits) leads to a halt.
- **What a halt needs.** `c/farend.cpp random` does one phase end on made-up words. Among 1.9 million of them, a halt came only where some
  suffix had N of at most 3 binary digits: 5,460 of 350,746 words with 1 digit, 310 of 154,558 with 2, 32 of 131,847 with 3, and
  none of about 1.27 million with 4 or more (words with a suffix of N = 0 were left out). With a real tail of 420 cells, none of 68,726 random words halts at the first plain run after the failed tick.

So the question for all three machines is a walk: read the blocks from the far end, add 2 - j for each, and ask whether the sum ever comes
back to about 3. The mean step is +0.63 to +0.68, the largest fall in the last word of each run is 12 to 19, and the reserve is in the table. If blocks were
independent draws with the frequencies seen, a fall through the present reserve would have a chance of about 10^-52, 10^-340 and 10^-279. That is an
estimate and not a proof: the blocks are written from the binary digits of the count itself, long runs of 0 among those digits
make large blocks, and nothing known rules such digits out. For the same reason a finite set of local patterns cannot be the whole proof: any
word with a low suffix can halt, and only the size of the count keeps the runs away from those. A search over run-length views of
up to 24 cells a side either reached a halt or passed 4*10^7 cases without closing.

## Is the T45 round the round of busycoq's SOC5255Group.v? (28 December 2026)

busycoq's maintainer proved the four T20 machines (`verify/SOC5255Group.v`, BB6 `9400a31`) with a word map `sweep` on words over
`sep`, `0`, `1`, an amortized score and finite window certificates (summary in `holdouts/recent-proofs/busycoq-bb6-dec28.md`). Table T45
(`1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---`, `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---`, `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`) has the
same rows as `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` but for D0 and E1. **Their rounds are not the same map.**

- Everything except D0 and E1 is shared, so the trips of a tick are the same on both tables. The two entries fire only at the end of a
  phase, and differently: in T20 they come in pairs (D0 = `1LA`, then E1 = `0RF`, 1 to 14 of each), in T45 one D0 (`0RE`) is followed by
  up to 15 E1 (`1RF`), and E1 also fires alone (`py/socport.py`, first 40 visits of the clock end from blank tape).
- Run from the 39 tapes of the T45 run at those visits, the T20 table gives the same next tape 22 times, another tape 12 times, and halts
  5 times. So T45 does not run T20's map on its own words.
- What may carry over is the shape of the invariant, not the map. SOC's words must stay *proper* (`sep` counts +1, a digit -1, no prefix
  below -1). Our T45 weight 2 - j of a block `1 x 1^(2j-1) 0` is that height if the block is read as one `sep` and j - 1 digits, and a T45
  phase end halts only when a suffix sum falls to about 3. But a T45 block carries only its size and one phase bit, not j - 1 free digits,
  so the T45 word is not SOC's word letter for letter. A port would need T45's own sweep (the phase map of `farend.py`, written as one pass
  of a number through the blocks) and a new score with its own window certificates. The Coq file itself was not read here: it is in a
  repository outside this project's reach, so this comparison rests on the summary and on the machines.

```sh
python3 holdouts/R02-clock-word/py/socport.py      # 40 visits, under a second
```

**The 14 local rules, in Coq.** The upstream reduction is generic: a machine is reduced to `sweep` once 14 rules on short tape pieces
hold for it (`rules tm q p r`: the cells `z = 00`, `o = 10`, `t = 1100`, four head forms, and the left end `emit`), each checked by
computation. `py/socrules.py` takes the upstream file (copy on the shared folder, BB6 `9400a31`) and asks Coq 8.20.1 about each rule
on its own. Upstream's `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` passes all 14 (the control). `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---`
(states A, B, C) and `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` (states B, C, D, those of upstream's TM53) pass 10: all the rules for
the digits `z` and `o` and the end of the word. They fail exactly the four that read the separator `t` going right (`atT`, `pcT`,
`jT`) and `emit`. No other choice of the three states makes all 14 hold, and no other separator word of up to 6 cells passes more
than these 10. So T45 runs upstream's digit part unchanged. What differs is the separator and the left end, which is where T45's
blocks `1 x 1^(2j-1) 0` of any size come in. A port has to replace the three separator rules and `emit` by T45's own (a separator of
unbounded size), give `sweep` the matching letter rule, and then redo the score.

```sh
python3 holdouts/R02-clock-word/py/socrules.py SOC5255Group.v BUSYCOQ/verify   # 4 s once the dependencies are compiled
```

## Automaton search on the maps (21 December 2026)

`automata/README.md`. Finite-automata reduction from blank tape (`far/farcheck.cpp`, new `BLANK=1`) with window,
run-length and run-learned DFAs on both sides finds no invariant for any of the eight machines with a proved map.
Single trips do halt on some words (T45 often, T14 for 863 of the 2^24 words of 24 cells), so the word cannot be
forgotten. For the T14 pair every word of the orbit lies in a small regular language L1 (runs of 1s of length 1
or 2 mod 4, single 0s, the last run 2 mod 4), on which no trip halts and P stays in L1 for every word of up to
40 cells. For all lengths that trip lemma is false: a word of 47 cells makes a trip halt (25 December
2026, `automata/README.md`, "Halting words in L1").

## Files

- `py/clockx.py`, `py/runx.py`, `py/runall.sh`, `py/gen_clockx.py`: the six new clock registrations, checks, runs, Lean.
- `py/orbitcheck.py` (the map against the plain run), `py/cwmodel.py` (phase map; `orbit`, `check`, `deep`), `py/cwreach.py` (cells a plain run reads),
  `py/cwfronts.py` (word fronts at failed ticks), `py/cwodds.py` (perturbed stack events), `py/gen_stdrules.py`.
- `py/farend.py` (T45 phase by phase: `orbit`, `check`, `digits`, `forecast`), `c/farend.cpp` (`follow` the end of a word alone; `random`: which words halt).
- `py/phase_words.py`: the words at the start and end of every phase of a run.
- `py/phase_probe.py`, `py/halt_words.py`, `py/rand_probe.py`: one phase from given or random words.
- `py/pstep_probe.py`, `py/stack_probe.py`, `py/cleanup_probe.py`: T88 trips, stacks and phase ends from random input.
- `py/forget_sweep.py`, `../../tools/py/satctl_forget.py`: the forgetting invariant search.
- `py/trip_tree.py`: T88 trips decided by a prefix of the word.
- `py/bbrun.py`: T88 abstract search with inner trips as black boxes (one trip, or `MODE=blank` the run from blank
  tape); `py/bbtrip.py`, `py/bbfix.py`: the same with exits tabled by the word's first cells or computed as a
  least fixpoint; `py/blackbox.py`: the windowed first version; `c/pexh.c`, `c/pexp.c`: every trip from words of
  up to N cells, by exit and by prefix; `py/bbrr.py`: the trip search with both sides as runs; `py/bbnest.py`: the same with the
  first level of inner trips run inline; `py/bbsum.py`: trip summaries (each inner trip replaced by everything it leaves on the
  right side), a least fixpoint; no halt found with 6 or 8 runs, but it does not finish inside nested clocks; `py/bbtick.py`: the same, with the
  word after a returning trip kept as one token "some word of P*(R)" so that a clock phase keeps one right side; it
  still passes 10^6 states on single trips (about 9,000 left sides times 12,000 right sides, many with tokens); `py/backward.py`, `py/near_miss.py`: halting patterns and how close the
  run comes to them.
- `far/farsearch.c`, `far/farcheck.cpp`, `far/dfa_window.py`: finite-automata reduction with the word unknown.
