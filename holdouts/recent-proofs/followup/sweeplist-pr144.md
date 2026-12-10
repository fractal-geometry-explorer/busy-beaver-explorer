# PR 144's accelerator on G10: what its halt looks like, and a machine-independent first layer (10 December 2026)

Busycoq pull request 144 (Alex Havrilla, Google DeepMind) proves that
`1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---` (G10, "list of block pairs with drifting separators") halts, by running
a proved accelerated stepper `stepB` 1,736,693 times. Its three tricks are a lazily shared drift over the list of
pairs (`Pref`, entries `PE u v ds mr`), closed-form carries through base-3 digit separators (`carryN_f`,
`localAdd`, `outCnt`) and fused rounds of a recurring local shape (`fusedM4A1`, `fusedLoop`). This note reports
what we learned by running their stepper, and what happened when we put the first trick into a generic engine.

## 1. The halt of PR 144, read off its own stepper

`holdouts/1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---/extract144/build.sh` extracts the computational part of the
PR's file (its lines 15 to 2043: the datatypes, `stepB`, `runB_N`) to OCaml with Coq 8.20.1 and runs it (23 s).
The soundness of `stepB` is proved in the PR (which we compiled on 9 December); the extraction and the OCaml
driver are trusted code. Facts at the last state before `BHalt` (`extract144/final.log`):

| quantity | value |
|---|---|
| `stepB` calls | 1,736,693 |
| halting mode | `MHalt6 0`: state F reads a 1 at the **right** end of the tape (9 items left of the head, 5 right of it) |
| block pairs in the lazy prefix | 3,335; the largest pairs are `u` = 18,973,566,504 and `v` = 8 blocks of `01` |
| ones on the tape at the halting configuration | **8,029,394,495,682** |
| encoded tape length | 16,058,788,984,684 cells |

The step count is not computed by the stepper. The left side of the run grows like the square root of the step
count (width 56,489 cells at step 2.99·10⁹, so width ≈ 1.03·√t), so if that law holds to the end the halt comes
near **10²⁶ steps**. That is an estimate only. Our own runs stopped at 8.83·10¹² steps, about 10¹³ times too early.

`extract144/trace.log` samples the stepper every 100,000 calls: the prefix grows steadily (37, 395, 578, ... 3,257
entries); at three samples (calls 1.1M, 1.3M, 1.5M) the prefix is empty and the whole tape is in the right-hand
list, after the head has swept it to the right.

## 2. `sweeplist`: lazy list sweeps without a machine-specific encoding

`tools/py/bbtools/sweeplist.py` is a run-length simulator in k-cell blocks (plain or back-symbol macro machine, as in
`rleaccel`) whose stacks may hold **list nodes**: N consecutive units of one template of P runs, stored by column
with one shared offset per column (PR 144's shared drift), plus column sums and minimums. When the head meets a
node, a **unit rule** for (state, direction, template) is proved by a symbolic run over one unit with its counts as
variables; it must leave the unit on the far side in the same state, never reading anything outside the unit. The
rule then moves the whole node across the head in one step: the template is rewritten, every column offset shifts by
its constant, and the step count N·c0 + Σ a_j(S_j + N·off_j) is added. Units that break a minimum split the node;
a node the head cannot cross is rotated by one run (no re-pairing of units is needed with the column layout).
Single units can also be crossed by their rule without a node. A third layer, **round jumps**, replays a whole
round symbolically over the window with each node as (length, column minimums, column sums), so k rounds can be
applied at once with an exact step count.

Validation: `tools/c/tapesteps.c` (plain simulator that prints state, head position and cells at given step counts)
and `bbtools.sweeplist_check` compare the engine with a direct run at sampled macro steps; `tools/tests/test_sweeplist.py`
(6 settings on G10 machines, 25 samples each) passes with no mismatch, and the BB(5) champion halts at exactly
47,176,870 steps at three block settings.

On PR 144's machine `sweeplist` (K = 2 with the back symbol) reaches 1.3·10¹⁰ steps in 40 s, about a hundred times
further than `rleaccel_rec` (10^8.7 in 90 s) and with node crossings of 5 to 30 pairs at a time. That is still a
factor of about 10¹⁶ short of the halt.

## 3. Screen of the stalled G10 holdouts

All 37 open G10 machines whose recorded runs stop below 10²⁵ steps were run for 25 s at each of K = 2, 2b, 3, 3b,
4b (`/mnt/project-files/g10-sweeplist/screen-20261210.txt`). None halted. Every best run stays well below the
machine's old limit (the old limits come from hours of C simulation or from machine-specific maps): for example
`1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` 10^13.5 (old 10^20), `1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---`
10^13.2 (old 10^22), and the chaotic defect-gas machines 10^6 to 10^9.

## 4. Why the generic layer stops short, and what the next layer needs

The round-jump replays on PR 144's machine fail for three reasons, which are exactly PR 144's other two tricks and
the part of the first one we left out:

1. **The near end of the list is peeled and refilled every round** (`node length changed`, `node without rule`):
   the head turns inside the first pair, and a new pair is pushed most rounds. PR 144's `Pref` handles this with a
   *stack* whose pending drift `ds` sits on each entry and accumulates outward (an entry's true drift is the sum of
   the `ds` of it and all nearer entries), with the minimum of the remaining entries `mr` stored per entry. The near
   pair can then be popped with its exact values and pushed back in O(1), while the rest stays lazy. A node with
   aggregate offsets cannot express that.
2. **The separators are not all equal**: right of the head the separators are `00`, `00 10^2` or `00 10 11^2`
   (PR 144's base-3 digit tags), so the list is heterogeneous and a sweep is a carry through base-3 digits
   (`carryN_f`). Per-unit rules handle each digit, but only one unit at a time.
3. **Rounds must be fused**: with about 10¹³ rounds before the halt, even an O(1) round is too slow. PR 144's
   `fusedLoop` jumps many rounds of one local shape at once (a − 2, b + 2 per round); our round replay would do the
   same once (1) is in place.

Next step, if this line is continued: replace the aggregate node by a `Pref`-style stack node (per-entry pending
drift and suffix minimum), let the round replay pop and push one symbolic near entry, and add digit-tagged
separators to unit templates. The test for success is to reproduce PR 144's halt (its 8,029,394,495,682 ones) with
the generic engine; then the stalled G10 machines with lists (`1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`,
`1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`, `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD`) are the ones to run.
The chaotic defect-gas machines will not be helped by any of this.
