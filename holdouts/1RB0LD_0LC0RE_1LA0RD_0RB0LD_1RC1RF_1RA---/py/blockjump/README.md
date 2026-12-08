# Block-cycle accelerator: from one left-end visit to the next

An exact simulator for this machine that jumps over the counting between two overflows of the left counter. It
needs no decoding of the digit words, which change from epoch to epoch here (4-cell binary digits, 3-cell and 7-cell
base-3 digits, junk digits, markers between sub-counters); it finds the counters from the run itself.

## How it works

At a jump the tape is cut into a **hub** `W` (a few cells around the busiest cell of the last 200,000 steps) and two
**sides**, each cut into **blocks** from the hub outwards.

- A *visit* to a side starts when the head leaves `W` into it and ends when it comes back. A block sees a stream of
  visits from the block inside it (entry states), and makes visits into the block outside it.
- The hub is finite, so with the returns of each side fixed (one return state per entry state, learnt from a real
  excursion on the current tape) its run is eventually periodic: it sends each side an eventually periodic stream of
  entry states.
- A block under an eventually periodic stream is a finite system too (its cells and the position in the stream), so
  it is simulated input by input until a (content, stream position) pair repeats. Its calls outwards form the next
  block's stream, again eventually periodic. With prefix sums over one cycle, the number of calls made, the steps
  spent and the content after any number `N` of inputs are arithmetic in `N` (Python integers, no size limit).
- **Every assumption is checked**: a block's return states are the ones the block inside it assumed, or the input
  is marked bad. A bad input deep in a side is mapped back, level by level, to the first hub call that depends on it,
  and the jump stops just before it. So every step of a jump is a step of the machine, simulated exactly in some block
  (a halting transition inside a block is a bad input too: a jump can never pass a halt).
- After a jump the machine runs directly for 200,000 steps (the overflow sweep happens there), a new hub is chosen
  and the next jump is tried with several hub widths and block cuttings. Block boundaries are put where excursions
  were seen to return in a state that depends only on the entry state (`make_cuts`), extrapolated periodically past the
  cells the window reached; where a block's returns still fail, the block's width is re-chosen (6 to 48 cells).

`sideacc.py` (blocks, levels, sides), `driver.py` (hub, one jump, block cutting), `run.py` (the loop),
`lrjob.py` (the same as a `longrun` job, every E1 logged with its tape context).

## Checked against direct simulation

The tape (cells, head, state) and the number of E1 transitions after each jump were compared with `../../c/tapeat.c`
(plain C simulation) at every jump end below 4·10^11 steps: the final version, 13 of 13 identical up to step
106,434,757,175; the version before it (no work budget, larger caps), 12 of 12 up to step 292,731,167,026 (and an
earlier one at 1,069,367, 9,327,410,887 and 106,434,756,855). A jump that runs out of its work budget only stops
earlier; it cannot change what a jump computes.

```sh
python3 run.py 4e11 val.txt                      # from blank tape, a T line after every jump
gcc -O3 -o tapeat ../../c/tapeat.c
./tapeat $(awk '/^T /{print $2}' val.txt) > ref.txt   # t lo pos state e1 tape, the same format
```

## Results

`results/`: the log of the run from blank tape to 3.02·10^119 steps (`run_1e119.log`: a `J` line per jump, an `E1` line
per near-miss with 12 cells before and 13 from the E cell, `JE1` the E1s inside the jump, always 0), the final tape
(`tape_3.02e119.txt`, a `T` line: step, leftmost cell, head cell, state, E1 count, cells) and `nearmiss.txt`
(`nearmiss.py run_1e119.log`). See the README of the machine (section "Overflow after overflow").

```sh
python3 run.py 1e300 log.txt results/tape_3.02e119.txt     # continue from the end of that run
```

A copy that takes any machine as a parameter, and its run on all open holdouts, is in `tools/py/blockjump/`
(`SWEEP.md` there).

## The wall at 5.41·10^279 and its fix (7 December)

From step 5.41·10^279 on the run made no progress: every jump covered 1.7·10^7 to 5·10^8 steps. The cause was the
block cutting on the right side, which by then is a long run of 3-cell base-3 digits: the cut widths learnt from the
direct stretch (10 and 11 cells) split digits, so every level's returns failed and its width was searched again from
6 to 48 cells, each try simulated up to 30,000 inputs, and the work budget ran out after a dozen levels. Three changes
in `sideacc.py` and `run.py`, none of which touches what a jump computes (every block is still simulated exactly and
every assumption checked):

- once the search has found a width that works, the next search tries that width first, and every search stops at
  the first width with no failure (the predefined widths stay the default for each level: forcing the found width on
  all later levels broke the left side at 8.2·10^475, a loop inside a block at level 134);
- the work budget per jump is 4·10^7 block steps (was 4·10^6);
- a side may have up to 4,000 levels (was 400; the tape is about 9,500 cells by 10^467);
- the jump target may grow past 10^300 calls (`escalate`), and step counts past 10^308 are printed without floats
  (`sci`).

With them, on the stalled tape a jump of 4.3·10^279 steps costs 150,000 block steps instead of exceeding 4 million.
Checked against plain C simulation (`../../c/tapeat.c`) at all 14 jump ends of the run from blank tape up to step
292,731,167,026: identical tapes, states and head positions (with the revised search the 14th jump ends 9 steps
earlier than with the first fix; C agrees with both).

The job `…-longp2-far2` went on from 5.41·10^279 with this version and passed 2.14·10^1253 steps (7,837 jumps, left end
at cell −4,234, right end at 20,703, 25,027 E1s, no halt) with jumps of up to 1.6·10^1253 steps; it is still running. `lrjob111full.py` is the longrun job that logs the whole left tape at every long P2
(jobs `…-longp2-fullctx` to 5.41·10^279 and `…-longp2-far2` from there on).
