# 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---

bbchallenge id 155590. A six-state holdout, decided outside: it never halts (section below). Family: **clock and word map (block grows by 2, the word is rewritten by 2^k excursions)** (with the four other clock machines of this batch).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RB |
| B | 1LC | 0LE |
| C | 1RD | 1LB |
| D | 1RA | 0RD |
| E | 1LB | 0LF |
| F | 0LB | --- |

## Decided upstream (28 December 2026): never halts

busycoq's maintainer proved it directly in the BB6 branch: [`verify/SOC5255Group.v`](https://github.com/ccz181078/busycoq/blob/4414527/verify/SOC5255Group.v) (commit 4414527), theorem `TM55.nonhalt`, on the mirror image.
Compiled here the same day (Coq 8.20.1 at 9400a31, 46 s; no axioms). One file proves four machines, 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---, 1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---, 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---, 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---: a few local rules, checked for each table, reduce all four to one counter, and a bound on the counter's gains, checked on finitely many short words, shows that it runs forever.
The proof was not read line by line here, and `coqchk` was not run.

The rest of this file is this repository's own work, written while the question was open.

## What it does

At every visit of the left end in state B the tape is `B>0 1^L 0 W`: a block of L ones and a word W of short
blocks. One step earlier the head was in state C on the first 1, one cell to the right: write `J(k, W)` for
`C>1 1^(3+2k-1) 0 W`.

**The clock.** `0 0 J(k, W)` reaches `J(k+1, W')` two cells to the left, where `W' = P^(2^k)(W)` for one fixed map
`P` on words. One application of P (a *P-step*) is one trip of the head into the word and back:
`L 0^3 1 A> W` → `L C> 1^3 0 W'`. The tick `k` is: the sweep (`0 0 C> 1^(3+2k) 0` → `1 0^(4+2k) 1 A>`),
one P-step, the ticks `0, ..., k-1` (each eats two of the zeros the sweep left), and the merge (`1 0 C>1` → `C>1 1 1`).
Its step count is `E + 12·2^k − 2`, E the total cost of the 2^k P-steps. Proved in Lean for every k and every word, whenever the 2^k P-steps all come back.

**The word.** Blocks 1, 1^3, 1^5, … with double 0s; P is irregular (some trips rewrite a long stretch). Not
identified.

**Phases.** A phase ends when a P-step does not come back (the front of the word has run out): the head goes left
over the unfinished recursion, the block is dissolved into the word, and a new phase starts from a short block.
Phases of the exact accelerated run with blocks of 9 or more:

| starts at step | block | last tick at step | block | ticks |
|---|---|---|---|---|
| 530 | 1^1 | 2,124 | 1^13 | 7 |
| 3,647 | 1^1 | 31,393 | 1^21 | 11 |
| 33,588 | 1^1 | 87,128 | 1^17 | 9 |
| 140,843 | 1^1 | 1,867,573 | 1^33 | 17 |
| 2,158,610 | 1^1 | 3,741,882 | 1^11 | 6 |
| 5,307,819 | 1^1 | 195,932,189 | 1^45 | 23 |
| 199,035,980 | 1^1 | 4,858,359,866 | 1^43 | 22 |
| 4,863,510,345 | 1^1 | 1.266·10^12 | 1^55 | 28 |
| 1.276·10^12 | 1^1 | 4.069·10^12 | 1^37 | 19 |
| 4.071·10^12 | 1^1 | 4.352·10^13 | 1^61 | 31 |
| 4.368·10^13 | 1^1 | 3.633·10^18 | 1^91 | 46 |

The run was followed to 3.634·10^18 steps (14 phases; block 1^5 at the last visit followed): no halt.

**Cycles (1 December 2026).** `py/cycles.py` of the clock family runs on top of `clock.py`. It finds the rounds
of ticks that repeat with a counter beside them, and does them by doubling: a cycle is the run from one tick with
k = 0 to the next, and 2^j cycles are memoized on the cells they read, in the outer run and inside the P-steps.
With it the run reaches the 26th phase, which starts at step 2.260·10^98, in 23 minutes, with no halt. Phase
starts: 1.555·10^19, 8.501·10^19, 5.960·10^23, 1.217·10^28, 2.180·10^32, 6.760·10^37, 1.328·10^44, 4.231·10^55,
4.105·10^65, 4.408·10^74, 4.155·10^81, 2.260·10^98. Up to step 10^17 it gives the same 221 visits as `clock.py`,
and the same whole tape after each of its 151 jumps.

**Halting.** The only halting transition is F on 1. F is entered only from E on 1 (0LF), and E only from B on 1 (0LE): the machine halts exactly when B reads a 1 with two 1s to its left, `1 1 B>1`. A normal tick cannot halt (it is proved to reach its end), so a halt can only come
at a phase end. Open: a closed form for P^(2^k) on the words that occur, what a phase end builds, and whether one
ever halts.

## Status

Never halts (outside proof, section above). From this repository's own work it is open.

- Lean, kernel (`lean/Clock.lean`): `tick` (the clock for every k and every word, for each tick whose 2^k P-steps all come back, with the exact step count),
  `tick_left_end`; from `lean/Rules.lean` (`rule_sweep`, `rule_merge`, written by
  `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/gen_clock.py` with `bbtools.symtm.prove`).
- Lean, kernel (`lean/Sweeps.lean`): the sweep rules of the self-loops.
- Lean, kernel (`lean/HaltPred.lean`, written by `python3 ../1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/py/halt_pred.py 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB--- 1 2 3`):
  every configuration that halts after exactly 1, 2 or 3 more steps; `halt_iff_2`: the machine halts two steps later exactly from `1 1 B>1`.
- Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in
  10,000,000 by `native_decide`.
- Trusted computation: `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py` (the tick done at once, P computed by running the machine
  and memoized) gives the same time, block and word as `tools/c/tmrun.c` at every visit of the left end in the
  first 2·10^10 steps (`tmcheck`), and follows the run through 14 phases to 3.634·10^18 steps without a halt.
- Trusted computation: `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/cycles.py` (cycles between two ticks with k = 0 done by doubling) follows the run into the
  26th phase, past step 2.260·10^98, without a halt. `check 1e17` gives the same 221 visits as `clock.py`, and the
  same whole configuration after each of the 151 jumps.
- ngramcps (widths 2–6), `bbtools.ctl` and `bbtools.invariants` (earlier batch runs): nothing.

## Scripts

- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB--- tmcheck 2e10` — compare with `tmrun` at every visit (a few minutes).
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB--- run 1000` — the phases up to 10^1000 steps.
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/cycles.py 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB--- 0 100` — the run with cycles done by doubling (10^98 steps in about 25 minutes);
  `... 0 check 1e17` compares it with `clock.py`.
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/gen_clock.py 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` — writes `lean/Rules.lean` and `lean/Clock.lean`.

## Next steps

Describe P^(2^k) on the words of the run in closed form (the word holds a counter that P counts down), accelerate a
phase end, and read off the map from one phase to the next.

## Pages

- [`pages/holdouts/1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---/explainer.html`](../../pages/holdouts/1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---/explainer.html)
- [`pages/holdouts/1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---/proof-status.html`](../../pages/holdouts/1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---/lean/check.sh
./tmrun 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB--- 20000000000 at B L 1500
python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB--- tmcheck 2e10
```

## The round map (4 December 2026)

This machine is the table of [`1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`](../1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/README.md) started in state B. That machine's run is now known exactly
round by round: at each moment the head stands on a new blank cell at the clock's far end, the tape is a word over V = 1100,
K = 00, Q = 10, and the next such word follows from a transducer whose token rules are proved in Lean for every
number of calls (`lean/Tokens.lean`, `lean/Counts.lean` there). The same map runs this machine. Its first round word
is `KQ` at step 8, and from there `python3 holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/py/roundmap.py direct 8 --start B` agrees with
the plain run at the first 8 round starts. Our state A is this machine's D.

- Trusted computation: `python3 holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/py/roundmap.py run 65 --start B` follows the run for 64 rounds
  in about 25 minutes. There is no halt in the first 10^26,210 steps, and the word of round 64 has 295,996 tokens.
- As for that machine, a halt needs a round whose C-calls die out before the last V or Q of the word (see its README).

## The phase map: one map for the four machines with this table (25 December 2026)

Lean (kernel) proves, with no hypothesis, that this machine halts from blank tape exactly when the orbit of the phase map from state B reaches `halt`: `startB_halts_iff` in `../1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/lean/Starts.lean`.
One step of the map does all the ticks the zeros and the trips allow, then runs cell by cell to the next tick start (`tools/lean/TM/ClockPhase.lean`).
The table is that of `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`, with the states renamed, started in its state B.
The same map, from other start states, decides the other machines with this table: `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`, `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`, `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---`.

The round map of `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` describes the same run in larger steps; it needs each round to be defined, while this statement has no hypothesis.

Check: the map's tick starts, computed by `R02-clock-word/py/cwmodel.py`, all occur in order in the plain run: 19 map steps in the first 6·10^6 steps (`R02-clock-word/py/orbitcheck.py`).
Whether the orbit reaches `halt` is open.

## A round-map question, in Lean (27 December 2026)

Kernel: `startB_nonhalt_of_rounds` in `holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/lean/RoundStarts.lean`. This machine is the table of `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` started in its
state B; that machine's round theorem (`next_sound`, about the table) applies from this run's first round word
`KQ` (step 8, by `rfl`): **this machine never halts if the round map is defined on every round word from
`KQ`.** It is defined for 50 rounds (a word of 39,592 tokens; `native_decide`). The round map, its potential and why
the calls should never die out are described in [that README](../1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/README.md).

## A long run in Lean (27 December 2026)

Native: `startB_still_running` in `holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/lean/RoundFar.lean` proves that this
machine makes at least 10^2,906,000 steps from blank tape: 97 rounds of the round map from `KQ`, with a fast proved
program for the round (`RoundFast.lean`). Whether a later round breaks down is open.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---`](../1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---/README.md): rename A→E, B→B, C→C, D→D, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror
- [`1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`](../1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---/README.md): rename A→D, B→A, C→B, D→C, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`](../1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/README.md): rename A→B, B→C, C→D, D→A, E→E, F→F; it is this table started in state D

<!-- end of related machines -->
