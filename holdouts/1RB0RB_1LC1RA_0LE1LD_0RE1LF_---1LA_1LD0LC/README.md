# 1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC

bbchallenge id 157319. A six-state holdout of BB(6), second of the family of six starting `1RB0RB` (holdout indices
31–36). **Open.** The tape is a row of blocks of 1s separated by single 0s. Every excursion sends a pass left from the
right end that rewrites 1s three at a time and ends at the first block whose length is ≡ 1 (mod 3) or ≡ 0 (mod 3)
(blocks of length ≡ 2 are crossed). The machine can halt only when such a pass ends on the *leftmost* block and its
length is a multiple of 3. The deepest passes creep towards the left end like a counter; the left end has not been
reached since step 234,511. In the model below each stage halts with a chance of about 14%, and there is no last stage.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RB |
| B | 1LC | 1RA |
| C | 0LE | 1LD |
| D | 0RE | 1LF |
| E | --- | 1LA |
| F | 1LD | 0LC |

Relatives: machines 31 and 33 of the family share `A = 1RB 0RB` and `B1 = 1RA` (the right sweep flips `11 ↔ 01`) and
the plan "a pass from the right end that stops at a block of a certain kind; a halt only at the leftmost block", with
other stopping rules (odd blocks for 31, singletons for 33). They are distinct machines, not equal up to mirror image
and renaming of states.

## What it does

**Where it can halt.** The only halting transition is E on 0. E is entered from C on 0 (moving left) and from D on
0 (moving right), so a halt is `0 C> 0` (`halt_c`) or `D> 0 0` (`halt_d`): both need two adjacent 0s. At every
excursion start in the first 3·10^6 steps the inside of the tape has no `0 0` (observed, not proved), so the place
to look is the left end.

**The pass** (`lean/Rules.lean`, all values, any surrounding tape). From the right end C, D, F walk left through a
block three cells per round, turning `1 1 1` into `0 1 1` (`pass`). What happens at the separator depends on the
length of the block mod 3:

| block length | what happens | theorem |
|---|---|---|
| 3n+1 | the pass stops, the head turns right (the separator becomes 1, joining the block to its left neighbour) | `stop_1` |
| 3n+2 | the pass goes on into the next block to the left, in state D | `cont_2` |
| 3n+3, a block to its left | C reads the separator, E the 1 before it, and the head turns right | `stop_3` |
| 3n+3, leftmost block | E reads 0: **halt** | `halt_3` |

Then the head returns right flipping pairs (`sweep_d`, `sweep_b`); the right end grows by about one cell per
excursion (√steps growth).

**The counter.** At step 235,323 (`counter_start`, `lean/Start.lean`, `native_decide`) the tape is

    Q (01)^333 A> 1,    Q = 1^2 0 1^5 0 1 0 1 0 1 0 1 0 1^3 0 1 0 1^5 0 1^5 … (84 cells, block lengths
                        2 5 1 1 1 1 3 1 5 5 1 1 3 1 1 1 5 1 1 3 1 1 1 3 5 5)

so the counter is 333 blocks of length 1, each of which stops a pass (`stop_1`). Most passes are shallow
(depths 748, 742, 740, … cells from the left end), and every so often one reaches into Q. The deepest pass so far
(macro simulator, mode 1):

| depth (cells from the left end) | right-end records (2 cells each) | step |
|---|---|---|
| 74 | 2,241 | 7.3·10^6 |
| 66 | 32,051 | 2.0·10^9 |
| 64 | 179,315 | 6.4·10^10 |
| 44 | 356,411 | 2.5·10^11 |

and none deeper up to 10^16 steps. The leftmost block is `1 1` (length 2, crossed by passes; reaching it gives a left
record), so a halt needs Q's leftmost block to change to a multiple of 3 first.

**Small counters halt.** Started on `Q (01)^m A> 1` (the configuration of `counter_start` with m pairs) the
machine **halts** for m = 6, 7, 8 and 10 (`lean/SmallCounters.lean`, `native_decide`; 10,242,162, 14,353,798,
9,883,538 and 14,655,530 steps), m = 9 (650,522,774 steps, at the second arrival at the left end; exact C
simulator) and m = 32 (34,310,997,492 steps, exact C simulator) and 39 (about 1.90·10^12 steps, `c/mrun.c`). Each
time the depth front reaches `Q` and the pass ends on a leftmost block of length 3n+3 (`halt_3`). For m = 11 … 20
the head reaches the left end in state D, which does not halt but starts a new, longer stage (see "Stages"; until 24 December this
section said that the front does not reach `Q` there). (Until 5 December this section said these arrivals came without a
halt: `mrun` mode 2 stops at the first new leftmost cell, which here is E about to read 0, one step before the halt.)

So the halting route through the left end is not just possible but what happens for some short counters, and any
invariant that rules out a halt from blank tape has to tell 333 pairs from those.

**No closed set of run residues.** The generic decider `rwlcps` (project files `closedsets/`: runs of 1, 2, 3 or 6
cells, counts exact below 2 or 3 and otherwise kept mod 1, 3 or 6, windows of 2 to 6 runs per side, both pair
alignments; 288 settings) finds no closed set: every setting reaches a halt in the abstraction or its configuration
limit. The abstract paths go through mid-sweep tapes, as for the pair-stack machines.

## Status

Open. Proved: the pass and its endings, including the halting one (kernel); the configuration at step 235,323
(native); halts from the same tape with 6, 7, 8 or 10 counter pairs (native). Not proved: the tape grammar (single 0s inside), hence that halting needs the left end; nothing is known
about whether the leftmost block ever becomes a multiple of 3. The macro simulator `c/mrun.c` (a copy of the one of
machine 31) runs 10^16 steps without a halt.

## What is proved

| result | level | where |
|---|---|---|
| halts exactly when E reads 0 | kernel | `step_none_iff`, `lean/Blank.lean` |
| no halt in 10^4 / 10^7 steps | kernel / native | `blank_runs_kernel`, `blank_runs_native` |
| the halting patterns `0 C> 0`, `D> 0 0` | kernel | `halt_c`, `halt_d`, `lean/Rules.lean` |
| the pass and its endings by length mod 3, all values, any context | kernel | `pass`, `stop_1`, `cont_2`, `stop_3`, `halt_3`; generated by `py/gen_rules.py` |
| the right sweeps | kernel | `sweep_d`, `sweep_b` |
| step 235,323 is `Q (01)^333 A> 1` | native | `counter_start`, `lean/Start.lean` |
| `Q (01)^m A> 1` halts for m = 6, 7, 8, 10 | native | `counter6_halts` … `counter10_halts`, `lean/SmallCounters.lean` |
| no halt in 10^16 steps; depth records above; halts for m = 9, 32, 39 | trusted | `c/mrun.c` (`./mrun <M> 2 1e16 1`) |

## For later

* Prove the tape grammar and summarise an excursion as a step on the word of block lengths; the endings of the pass
  are proved, the return sweep and the right end are not.
* The counter that drives the depth front, and a law for the epoch length; why m = 6 … 10 halt and which m do not.
* Whether the leftmost block can ever become a multiple of 3 when a pass reaches it.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC/lean/check.sh
gcc -O2 -o mrun holdouts/1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC/c/mrun.c && ./mrun 1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC 2 1e12 1
```

## Pages

- [`pages/holdouts/1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC/explainer.html`](../../pages/holdouts/1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC/explainer.html)
- [`pages/holdouts/1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC/proof-status.html`](../../pages/holdouts/1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC/proof-status.html)

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the left. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).

## Stages (24 December 2026)

Measured and modelled, not proved (`c/stage.cpp`).

**The left part runs on its own.** From step 235,324 to 10^10 the head enters the left 748 cells 35,351 times, always in state F,
and always leaves them in state A. Right of them it only sweeps across. So the left part can be run alone, one visit after another, at about
45 steps per visit. After V visits the full run has made about 8*V^2 steps. This gives the same depth records as the full run (depth
44 at visit 177,716, which is right-end record 356,411) and the same halts for m = 6 to 10, 32 and 39.

**How a stage ends.** Three things can happen when the head reaches a new cell at the left end:

| state on the new cell | what follows |
|---|---|
| C, then E | halt |
| D | a *reset*: the head sweeps right over the whole tape and leaves `Q' (01)^m' A> 1`, a stage as long as the whole tape so far |
| F, then D | the stage goes on, two cells longer |

The run from blank tape has had resets at widths 15, 23, 27, 39, 83 and 751. The stage of 333 pairs is the one after width 751.

**Chance of a halt per stage.** 320 short stages were run: 8 words `Q` (2 from the run, 6 written by resets of short stages) with m = 1 to 40. 293 of
them ended within 2*10^6 visits: 252 resets and 41 halts, so about 14% halt. No stage was seen to repeat.

**How long a stage lasts.** Visits that go 2 cells deeper are 15% rarer (10^8 visits of the run's stage). Carried on to the left end, this gives about
10^27 visits for the present stage; the lengths of the short stages give about 10^24. In machine steps this is roughly 10^48 to 10^56.
Each reset writes a tape about as long as the number of visits, so the next stage needs a number of visits exponential in that.

**Odds.** If every stage halts with a chance near 14%, independently of the others, the machine halts with probability 1, after about 7 stages on average. Even the present
stage is far out of reach of direct simulation. Not proved: that the head always enters the left part in state F, that every stage ends, and that the chance does not
shrink for long stages.
