# 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC

bbchallenge id 181043. One of the six-state holdouts whose halting from blank tape is open (group G07).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RC |
| B | 1LC | 0RE |
| C | 1LD | 0LB |
| D | 1RA | 1LC |
| E | 1RA | 0RF |
| F | --- | 0RC |

## What it does

A *visit* is a step at which the head extends the tape to the left in state D. The tape is then

    0^inf  D>0  1^n  R  0^inf

and one sweep later it is the same with `n + 2` and a new region `R`: D0 -> 1RA, the head crosses the block
(`A> 11 -> 01 A>`, 4 steps a pair), works in `R`, and runs home over `1 (01)^(n/2)` in state D, turning it back into
1s. What happens in `R` does not depend on `n` (checked against the direct run, below).

It is easiest to read the tape in pairs aligned to the block: `a` = 01, `b` = 11, `c` = 10, `z` = 00
(`py/pairs.py` prints what each state does to a pair). At a visit `R` is a string of `a` and `b` with a single 1 at
the end. The pairs next to the block change at nearly every visit, deeper ones more and more rarely, like the digits
of a counter; but no independent digits were found: the depth a sweep reaches has a smooth geometric distribution
(each extra 17 cells or so halves the frequency), and the region behaves like a chaotic counter.

Two things can interrupt this, and both need the head at the far end of `R`:

* an **event**: the head comes home in state C instead of D. C turns the block `1 (01)^(n/2)` into `0 (10)^(n/2)`,
  i.e. a fresh reservoir `a^(n/2 + 2)`, the old region becomes a short *tail* behind it, and the block restarts at 2;
* a **halt**: F reads 0. In pairs: `B> b` leaves `z F>`, and `F>` halts on `a` or on a blank pair (it turns `b` into
  `c` and comes back in state C, and `c` into `b`). In every run of the shortened models below, the halt is at
  the blank far end.

Events so far, after visits 5, 9, 29, 137 (`R` = 303 cells) and **167,887**:

| | |
|---|---|
| visit before the event | 167,887, block `1^335,500` |
| head leaves the region in state C | step 84,443,579,279 |
| new region | `a^167,752` + a 305-cell tail = 335,809 cells |

The counter now has to eat 335,504 cells of fresh reservoir at about 17 cells per doubling of the number of visits:
the next event, the next point where a halt is possible, is of the order of **2^19,000 visits** away.

### Why the counter was not decoded

The brief for this pass was to decode the counter (digits, increment, overflow) so that the next event could be
predicted. For the sibling 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD this works: its fresh reservoir is a chain of
independent mod-4 counters, and its run was accelerated exactly through 2.8e36 visits. Here it does not: from a fresh
reservoir (`c/fresh.c`) the search that finds the sibling's counters (a block of cells whose content, at the
sweeps that reach it, is a function of its own previous content) finds nothing here, and the depth statistics are
those of a random walk, not of an odometer.

## The visit frame in Lean (27 December 2026)

Kernel only, for every block length and any tape `R` on the right (the three machines of the family share the text;
their E1 and F rows do not enter):

| rule | from | to | steps |
|---|---|---|---|
| `out` | `0^inf D> 0 (11)^n R` | `0^inf 1 (01)^n A> R` | 4n+1 |
| `home` | `0^inf 1 (01)^n 0 D> 1 R` | `0^inf D> 0 (11)^(n+2) R` | 2n+4 |
| `event` | `0^inf 1 (01)^n 0 C> 1 R` | `0^inf D> 0 1 1 (01)^(n+1) 0 R` | 2n+5 |

(`lean/Frame.lean`, generated with `bbtools.symtm` by
`holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/py/gen_frame.py`.)  `lean/Visit.lean` puts them together:
if the work in the region, started in state A with a 1 on its left, comes back onto that cell in state D without
going further left (for every tape beyond it), the visit with n+1 pairs reaches the visit with n+2 pairs and the
new region (`visit_next`); coming back in state C, it reaches the visit with one pair and region
`(01)^(n+1) 0 R'` (`visit_event`).  This is the README's "what happens in R does not depend on n", as a theorem.
`lean/Pairs.lean` has the pair table (`py/pairs.py`) as 48 Lean rules for any tapes on both sides: what each state
does to `a` = 01, `b` = 11, `c` = 10, `z` = 00, entering from the left (`_l`) or from the right (`_r`).

## A proved bound (27 December 2026)

`lean/VisitSim.lean` turns the visit laws into a program and proves it sound: `vstep` runs the region work of one
visit on a finite window (the region list and `j` block pairs with a sentinel 1, j = 0..3, until the head comes back
onto the sentinel) and applies `visit_next` or `visit_event` with the step count; `vrun` repeats it, and
`vrun_sound` says that if the machine is at a visit at step t, it is at the visit `vrun` computes at the step it
computes. The out and home sweeps cost nothing to compute, so a visit costs about 140 steps of region work instead
of about 2n.

- `lean/Bound.lean`: the first visit used is the one after 200 steps (kernel); 400,000 visits by compiled evaluation
  (`native_decide`, 40 s) give **no halt in the first 246,112,911,822 steps** (`no_halt_far`), through the event at
  visit 167,887 (where the region becomes 335,809 cells long) and 232,112 visits beyond it.
- `lean/KBound.lean` (with `KData.lean`, `KB0.lean`-`KB3.lean`, written by `py/gen_kbound.py` from the output of
  `lean/KDump.lean`, not tracked; all done by `lean/check_kernel.sh`, which is not part of `check.sh`): the same up to the visit just before that event, by the kernel alone: **no halt in the
  first 84,442,906,615 steps** (`no_halt_kernel`, axioms `propext` and `Quot.sound`), in 336 runs of `vrun` of at
  most 500 visits each, chained by `vrun_sound`. The states between them come from the compiled simulator. The event itself is out of reach of the kernel: its result holds a list of 335,807 cells.

### The events as a rule over sizes

With the simulator the events read as follows (visits counted from the first one, after 5 steps):

| event at visit | pairs in the block | region after | visits since the last event |
|---|---|---|---|
| 9 | 3 | 35 | 4 |
| 29 | 19 | 83 | 20 |
| 137 | 107 | 303 | 108 |
| 167,887 | 167,749 | 335,807 | 167,750 |

The block gains one pair per visit and is reset at each event, so at an event it has one pair fewer than the number of
visits since the last one. The event itself is `visit_event`: the block of n+1 pairs becomes the reservoir `(01)^(n+1) 0` in
front of the old region, and the next visit has one pair. So the whole question is how long the counter at the left
of the region takes to eat a reservoir of 2n+1 cells. Measured after the event at visit 167,887 (4 million visits,
3.4e13 steps, `vstep`): the counter reaches cell 214 of the reservoir at visit 188,278 and cell 322 at visit
3,424,802, about 17 cells per doubling of the visit count (least squares over 14 samples). Its 335,809 cells then
take about 2^20,000 visits, so no run reaches the next event, and a rule that jumps to it would have to predict the
counter's state at overflow. That is the open part: the counter has no regular digits (see above), so the event map
`n -> next n` is about `2^(2n/17)` in size but its outcome at the far end (event or halt) is not computable from the
sizes alone.

## Status

Open (cryptid-like: a chaotic counter, and something like a coin toss at each of an unbounded sequence of ever
rarer events).

- **Kernel / native_decide:** `lean/Blank.lean` (halting configurations; 10^4 and 10^7 steps); kernel: the visit frame, the visit-to-visit laws and the pair table (`lean/Frame.lean`, `lean/Visit.lean`, `lean/Pairs.lean`, above).
- **Proved:** no halt in the first 84,442,906,615 steps (kernel) and 246,112,911,822 steps (`native_decide`), `lean/Bound.lean`, `lean/KBound.lean` (above).
- **Computed (trusted):** no halt in 1.1e11 steps (direct C run), which includes the event at visit 167,887.
  `memosim` (in `holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE/c/`) reproduces the direct run exactly at the
  level of visits: block, `R` and step count agree at each of 20,000 visits after visit 200, and it finds the event
  at visit 167,887 at the same step with and without its memo table. `c/resetsim.c` (earlier pass) cuts the block to
  40 cells at every visit and agrees with the true `R` at the first 30,000 visits.
- **Heuristic:** the front speed and the 2^19,000 estimate. The small-block model: `c/smallblock.c` runs the real
  machine from a random region with the block cut back to 4 cells at every visit, so that events follow each other
  quickly. All of 2,000 runs (regions of 8 pairs) halt within 8 events, all of 500 (16 pairs) within 13, each time
  with nothing but blank tape right of the head; about a quarter of the far-end contacts halt. If the real events
  behave like these, the machine halts almost surely, after a number of steps far beyond any simulation.
- **Not proved:** that a halt can only happen at the far end. The parity-window closed language that proves this for
  the `..._1RA1RF_---1RD` sibling (`py/fctl.py` there) allows halts in non-blank contexts for this machine with windows
  up to 10 cells. Plain `bbtools.ctl` finds no closed language at all (the pair alignment inside the block is lost).
- **Open:** whether some event halts.

```sh
gcc -O2 -o memosim holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE/c/memosim.c
./memosim 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC 200 20000 check       # against the direct run
./memosim 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC 200 3000000000 40     # the event at visit 167,887
gcc -O2 -o smallblock holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/c/smallblock.c
./smallblock 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC 8 2000 1 1 40      # the small-block model
python3 holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/py/pairs.py 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC
gcc -O2 -o resetsim holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/c/resetsim.c -I tools/c
./resetsim 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC L D 1 40 2 30000 check
```

## Shared tools (this folder)

| file | what it does |
|---|---|
| `c/resetsim.c` | the run with the block cut to a fixed length at every visit (any machine of the group) |
| `c/rvis.c` | the same with a record per visit: depth reached, length and first cells of `R` |
| `c/fresh.c` | the family from a fresh reservoir: depth and cells per double visit |
| `c/smallblock.c` | the small-block model from random regions: how many events before a halt, and where the halt is |
| `py/pairs.py` | the pair macro table of a machine |
| `../1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE/c/memosim.c` | exact visit-level simulator with step counts |
| `../1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD/py/fctl.py` | closed tape languages with a parity feature, and their Lean certificates |

## Next steps

The next event is out of reach of simulation and the counter is not regular. What could still be done: a closed
language richer than parity windows that proves "halts only at the far end" (as for the sibling), and a
description of the tail left by an event precise enough to say which contacts halt.

## Pages

- [`pages/holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/explainer.html`](../../pages/holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/explainer.html)
- [`pages/holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/proof-status.html`](../../pages/holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/lean/check.sh
```
