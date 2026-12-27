# 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---

bbchallenge id 74449. One of the six-state holdouts whose halting from blank tape is open. Family: **clock and word map (block grows by 3)**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LC | 0RB |
| C | 0LE | 1LD |
| D | 1LB | 1LA |
| E | 0RA | 1LF |
| F | 0LA | --- |

## What it does

At every visit of the left end in state B on a 0 the tape is `B>0 1^L 0 W`: a block of L ones and a word W of short
blocks. One step earlier the head was in state D on a **0** one cell to the right (D writes the 1 and moves left):
write `J(k, W)` for `D>0 1^(3+3k) 0 W`, so that the visit has `L = 4+3k`.

**The clock.** `0 0 0 J(k, W)` reaches `J(k+1, W')` three cells to the left, where `W' = P^(2^k)(W)` for one fixed
map `P` on words. One application of P (a *P-step*) is one trip of the head through the word and back:
`L 0^4 B> 0 W` → `L D> 0 1^3 0 W'`. The tick `k` is: the sweep (`0 0 0 D> 0 1^(3+3k) 0` → `0 1 0^(5+3k) B> 0`,
the block becomes 0s), one P-step, the ticks `0, ..., k-1` (each eats three of the zeros the sweep left), and the
merge (`0 1 0 D>0` → `D>0 1 1 1`). Its step count is `E + 16·2^k − 3`, E the total cost of the 2^k P-steps.
**Proved in Lean for every k and every word, whenever the 2^k P-steps all come back** (`lean/Clock.lean`), the same clock as the five machines of
`holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` with growth 3 and the head on the 0 left of the block
(`py/gen_clock.py` of that folder now takes the growth, the head cell and the shape of the sweep as parameters).

Unlike in that family, a P-step is long: it inverts every block of the word on its way right (`1^n` → `0^n`
between single 1s) and restores it on the way back, with small ticks of the same kind inside (`0 0 0 D>0 1^3`
deep in the word), so P reads the whole word; the accelerated run computes P with those inner ticks done at once.

**Phases.** A phase ends when a P-step does not come back. Phases of the exact accelerated run with 3 or more ticks
(`py/clock.py` of the clock family, checked against `tools/c/tmrun.c` at every visit of the left end in the first
2·10^10 steps):

| starts at step | block | last tick at step | block | ticks |
|---|---|---|---|---|
| 461 | 1^3 | 711 | 1^9 | 3 |
| 1,396 | 1^4 | 7,695 | 1^19 | 6 |
| 3,246,458 | 1^22 | 14,139,344 | 1^34 | 5 |
| 51,738,209 | 1^4 | 13,776,774,060 | 1^55 | 18 |
| 213,231,975,889 | 1^22 | 1.412·10^13 | 1^61 | 14 |

Phases do not always restart from a short block (1^22 twice). Between the last two the run does something new: the
visits at steps 26,873,638,645 and 53,065,176,208 still have the block 1^55, while the next block of the word grows
by 3 (`1^55 0 1^11` → `1^55 0 1^14` → `1^55 0 1^17`, `tools/c/tmrun.c`) and the time doubles: a clock on the second
block, whose ticks have `1^55 0` on their left instead of three 0s and so are not covered by the theorem. The same
happens after step 1.412·10^13.

**Cycles (1 December 2026).** Traced tick by tick, the second clock is made of ordinary ticks: the head turns the
block 1^55 into 0s as in a sweep, and the clock then restarts with these 0s on its left. The ticks k = 0, 1, 2, …
follow each other, each one 3 cells further left. The run ends when the 0s run out. The 1s it leaves behind on the
left form a counter: the next round of ticks starts again with k = 0 at the same cell, with that counter one step
further on. The old run did these rounds one by one, a few thousand a second, and so it stopped at 1.46·10^13
steps. `py/cycles.py` of the clock family does them by doubling: a *cycle* is the accelerated run from one tick
with k = 0 to the next. 2^j cycles are memoized on the window of cells they read, as `Clock.Q` does for P^(2^k).
The same memo runs inside the P-steps, where the word holds counters of the same kind. The run gets to
1.2·10^29 steps in 25 seconds, and to 2.515·10^57 steps in 20 minutes, with no halt. It gives the same visits as
the old run, and the same whole tape after each of its 58 jumps, up to step 3·10^13.

**Halting.** The only halting transition is F on 1. F is entered only from E on 1 (1LF), and E only from C on 0 (0LE): the machine halts exactly when C reads a 0 with two 1s to its left, <code>1 1 C&gt;0</code>. A normal tick cannot halt (it is proved to reach its end), so a halt can only come where a P-step does not come back.

**Open:** a closed form for P on the words that occur, for the counter of the cycles, and whether
`1 1 C>0` can ever occur.

## A long run in Lean: no halt in 10^300 steps (27 December 2026)

`lean/FarRun.lean` (`still_running`, `native_decide`, `lean/check_far.sh`, about 2 minutes) follows the run from blank tape. The
tape is cut in front of the head, and the visits of the head to the right half and to the left half are two lists that answer
each other. On this machine these lists are very short once repeated words are counted: after 10^7 steps the list at any
place has at most about 170 letters. Where the visits at the cut repeat a word, all the copies are taken at once and each half
is followed through its blocks of eight cells. The program is `tools/lean/TM/Duet.lean` with `TM/Dialogue.lean`, proved right
for every machine (`farBlank_sound`, kernel); only the choice of the cuts and words is unproved, and a wrong choice can only make
the check fail. The number of repetitions doubles about every two such jumps, and the time grows roughly like its exponent
to the power 2.8.

## Status

Open.

- Lean, kernel (`lean/Clock.lean`): `tick` (the clock for every k and every word, for each tick whose 2^k P-steps all come back, with the exact step count),
  `tick_left_end`; from `lean/Rules.lean` (`rule_sweep`, `rule_merge`, written by
  `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/gen_clock.py` with `bbtools.symtm.prove`).
- Lean, kernel (`lean/Sweeps.lean`): the sweep rules of the self-loops.
- Lean, kernel (`lean/HaltPred.lean`, written by `python3 ../1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/py/halt_pred.py 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA--- 1 2 3`):
  every configuration that halts after exactly 1, 2 or 3 more steps; `halt_iff_2`: the machine halts two steps later exactly from `1 1 C>0`.
- Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in
  10,000,000 by `native_decide`.
- Trusted computation: `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py` gives the same time, block
  and word as `tools/c/tmrun.c` at every visit of the left end in the first 2·10^10 steps (45 visits, `tmcheck`), and
  follows the run to step 1.46·10^13 without a halt.
- Trusted computation: `py/clocktest.py` — tick k = 2^k applications of P, k = 0..9 in the phase from step 51,738,209
  (by running the machine, before the proof).
- Trusted computation: `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/cycles.py` (doubling over the cycles between two ticks with k = 0, on top of `clock.py`)
  follows the run to step 2.515·10^57 without a halt. `check 3e13` gives the same 61 visits as `clock.py`, and the
  same whole configuration after each of the 58 jumps, including 468 jumps inside P-steps. P with jumps gives the
  same result as P without them on 464 words of the run up to 1.1·10^20 steps.
- C (`tools/c/tmrun.c`): no halt in 1.2·10^11 steps.
- ngramcps (widths 2–6), `bbtools.ctl` and `bbtools.invariants` (earlier batch runs): nothing.

## Scripts

- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA--- tmcheck 2e10` — compare with `tmrun` at every visit (about 15 minutes).
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA--- run 14` — the phases up to 10^14 steps (slow after 1.4·10^13).
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/cycles.py 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA--- 0 60` — the run with cycles done by doubling (10^57 steps in about 20 minutes);
  `... 0 check 3e13` compares it with `clock.py` (about 4 minutes).
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/gen_clock.py 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` — writes `lean/Rules.lean` and `lean/Clock.lean`.
- `python3 py/clocktest.py 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA--- B 1000000000 51738209 3` — the clock test;
  `py/clocktest2.py` is the general form (any end of the tape, a prefix before the block, blocks of a repeated word),
  used for the three digit machines of batch 4.

## Next steps

Describe the counter that the cycles count in closed form, so that a phase end can be done at once. Then describe P
in closed form.

## Pages

- [`pages/holdouts/1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/explainer.html`](../../pages/holdouts/1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/explainer.html)
- [`pages/holdouts/1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/proof-status.html`](../../pages/holdouts/1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/lean/check.sh
holdouts/1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/lean/check_far.sh    # 10^300 steps, about 2 minutes
./tmrun 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA--- 20000000000 at B L 1500
```

## The phase map (9 December 2026)

`lean/PhaseMap.lean` instantiates the generic phase map of `tools/lean/TM/ClockPhase.lean` (kernel only) and proves `halts_iff`, with no hypothesis: the machine halts from blank tape exactly when the orbit `CP.orb spec .A` reaches `halt`. One step of the map goes from one tick start to the next: every tick the zeros on the left allow, then either the stack of a failed tick (theorem `part`: after R < 2^K returning P-steps of tick K the tape left of the head writes R in binary) or the tape past the used zeros, then a checked plain run. Here g = 3 and the stack digit is `0 1 0`.

- **Runs.** `py/cwmodel.py` (in `holdouts/R02-clock-word/`) matches the visits of `clock.py` with blank left tape to 5.3·10^10 (14 visits, block offset +1). Most map steps are short steps on stack zeros (8.8 million of them by 10^12 steps), so the orbit was not followed further.
- **Classes.** The stack events alternate between two classes of word front: `1010…` (3 cells from a halting front) and `1111…0…` (no 8-cell front halts there).
- **Odds.** Re-drawing the low 16 binary digits of R, or all of R, at the first 30 stack events gave no halt in 1,800 trials; random word fronts halt in 3% (8 cells) and 6% (30 cells) of trials. The real fronts stay 3 cells away.

Tools and the four machines together: [`../R02-clock-word/README.md`](../R02-clock-word/README.md).

## The same map for the other machines with this table (25 December 2026)

`lean/Starts.lean` (kernel) proves that the phase map of `lean/PhaseMap.lean`, started in another state, decides the other holdouts with this table:

| machine | start state | theorem |
|---|---|---|
| `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` | B | `startB_halts_iff` |

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD`](../1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD/README.md): rename A→D, B→A, C→B, D→F, E→C, F→E and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->

## chain2x run (10 December 2026)

The split-tape engine `tools/py/chain2/chain2x.cpp`, run exactly on its mirror image (`--mirror`) from blank tape, reaches 6.23·10^149 steps without a halt (110-minute run; the longest earlier run reached 2.515·10^57 steps (its own accelerated run)). Its event tapes equal plain C simulation up to about 10^10 steps. See `tools/py/chain2/screen_f08_so/README.md`.

## nestwin run (25 December 2026)

**No halt in the first 10^899 steps** (trusted computation, exact, from blank tape, 7 minutes of one core). The engine is
[`tools/py/nestwin/`](../../tools/py/nestwin/README.md), a memoised window that grows around the busiest cell. It serves this
machine and `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD`. It equals plain steps at 500 random stops up to 10^10 steps, and at step 1.5·10^174 its tape, head and
state are the same as those of the separate engine chain2x. A second run with other windows gives the same tape at 10^349 steps.
A deeper run does not show that the machine never halts.
