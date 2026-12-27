# 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD

bbchallenge id 58767. Halting from blank tape is open. **The machine is a ternary counter on a list of gaps, and
halting is proved (Lean, kernel) to be equivalent to an explicit counter model reaching one of two patterns** (while
the counter stays inside its rules; with nothing assumed, to a hybrid model that falls back to machine steps outside them).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1LC | 1RF |
| C | 1RA | 0LD |
| D | 0LC | 0RE |
| E | 1LD | --- |
| F | 0RC | 0RD |

## What it does

Write the tape as **gap words** `0^g 1`. At the sample points (head in C next to `1 1 1` at the left end, about to
sweep right) the configuration is

    0^∞ 1 1 1 C> 0 0 1 [0^g1 1] [0^g2 1] ... [0^gk 1] 0^∞          state: the gap list [g1, ..., gk]

Most gaps are 3, so the list is blocks `3^m` (that is `(0001)^m`) separated by a few other gaps. Consecutive samples
from step 8,767 (`3^m` is a block, other numbers are single gaps):

    3^3  5     3^34 1 1 1  3^5  1 1 1 1 0
    3^4  1 1 1 3^35 1      3^5  1 1 1 1 0
    3^6  1     3^35 1      3^5  1 1 1 1 0
    3^7  5     3^34 1      3^5  1 1 1 1 0
    3^8  1 1 1 3^34 5      3^4  1 1 1 1 0

**One bounce rewrites the list** (proved, see below). C sweeps right, carrying `0 0 1`, over gaps 3 and 5, the pairs
(0, 1) and (2, 3) and the run (0, 0, 3, 3); at the first other pattern it turns back:

| stop | becomes | return |
|---|---|---|
| 1, x | x+2 | normal |
| 2, 1 | 3, 0 | normal |
| 0, x+2 | 1, 0, x | normal |
| 4, 1, x+2 | 1, 1, 1, 1, 0, x | normal |
| 2 / 0 at the end | 5, 1, 0 / 1, 0 | normal |
| x+7 | 1, 0, x+1 | special |
| 4 / 6 / 2, 0 at the end | 1, 1, 1, 1, 0 / 1, 0, 0 / 3, 0 | special |
| 0, 0, 0 or 4, 0 | the machine halts (E reads 1) | |

Going back, every 5 passed becomes 1 1 1. A passed (0, 1) is deleted and switches normal to special (special back
to normal, inserting 1 1 1); (0, 0, 3, 3) becomes 3, 0, 1 (normal, switching to special) or 5, 3 (special); (2, 3)
becomes 3, 0, 1 (normal) or 5, 3 (special, switching to normal). At the left end a normal return puts a 3 in front of
the list, a special one 1 1 1.

**It is a ternary counter.** Read the separators `1 1 1`, `1`, `5` between blocks as digits 2, 1, 0 (least
significant first). Then a bounce is a decrement: the zeros (5) below the first nonzero digit become 2 (1 1 1); a 2
becomes 1 and gives a 3 to the block before it; a 1 becomes 0 and takes a 3 from the block after it; the first block
gains one 3 per bounce. The separators `1 0 1`, `2 1`, `0` form a second kind of digit that never passes the borrow
on: each cycle of three moves a 3 from the block after it to the block before it, so it lasts until the block after
it runs out. Blocks that run out bring the rarer patterns (merges, the special return), and the end of the list
grows by the end-of-tape stops. This is the base-3 picture seen at the right extensions: blocks lose 6, 18, 54, 162
copies per cycle counted from the end.

## What is proved (Lean, kernel; `lean/check.sh` prints ALL CHECKED, no `sorry`)

- `lean/Counter.lean`: 29 symbolic pieces from `py/counter.py` (bbtools.symtm), and by hand the gap list
  semantics (`gw`, `gws`, `cfg`), the scan (`scanM`, `stopM`), the return (`retStep`, `retAll`), the left end
  (`finish`) and `bounceM`, with **`bounceM_next`** (a `next` of the model is a run of the machine of at least one
  step, for every gap list) and **`bounceM_halt`** (a `halt` is a halting configuration).
- `lean/Model.lean`: `blank_to_cfg` (blank tape reaches `cfg [1, 1, 1, 1, 0]` in 71 steps, kernel `decide`), and
  **`halts_iff_model`**: if the model started at `[1, 1, 1, 1, 0]` never gets `stuck`, the machine halts from blank
  tape **iff** the model reaches `halt`. Axioms: propext, Classical.choice, Quot.sound.
- `lean/Hybrid.lean` (12 November): the model made total. `hstep` makes a bounce of the gap counter where `bounceM`
  is defined and a single machine step (on the configuration written out as two lists) where it is `stuck`.
  **`halts_iff_hybrid`: the machine halts from blank tape iff the hybrid run from `[1, 1, 1, 1, 0]` reaches `halt`,
  with no hypothesis.** `hrun_of_runM`: while the gap counter is not stuck the hybrid run is the gap counter's run.
  `model_runs_kernel` / `model_runs_native`: 200 / 30,000 bounces of the gap counter without halt or stuck. The
  fallback explains nothing about the uncovered patterns; it only removes the hypothesis from the statement. **Re-entry (10 December):** the fallback now reads the configuration back as a gap list
  after every machine step (`decode`, checked against the written-out configuration by
  `tools/lean/TM/Hybrid.lean`), so after an uncovered pattern the hybrid run is back on the gap counter at the next
  sample point. `reenter_examples` (kernel): of the 945 small lists `P ++ [a, b, c, 3, 3]` (a ≤ 8, b ≤ 6, c ≤ 4,
  P empty, `3 3` or `5 3`), 411 are stuck; from each the hybrid run halts (6) or is back on the gap counter within
  230 moves.
- `lean/Rules.lean` (`py/rules.py`): the plain sweep rules; `lean/Blank.lean`: halting configurations, no halt in
  10^4 (kernel) / 10^7 (native) steps.

## Checked, not proved

- `c/gapdump.c` reads the gap list off the real machine at every sample point; `py/model.py check` confirms the
  model (run-length version) at all 129,587 bounces up to 2·10^10 steps, and the flat transcription of the Lean
  definitions (`bounce_lean`) on the first 2,979.
- `py/model.py far` (many bounces per step: ternary-counter jumps, checked against single bounces for 3·10^7
  bounces, and periodic extrapolation, each one re-run over one period at the far end): no halt and no stuck pattern in 870 s, about 10^89 bounces; the list grows to 371 entries, the first blocks to about 90 digits.
- **The hybrid model far (14 December, brainstorm-50-dec14 item 31).** `halts_iff_hybrid` falls back to machine steps
  only where the gap counter is `stuck`, so how far the counter alone goes says how far the hybrid run is the counter.
  `py/hybrid_far.py` (ternary jumps and single bounces, both exact; no extrapolation): **no stuck pattern and no halt in
  the first 623,571,450 bounces** (101,767,938 jumps, 26 minutes), 20,000 times the 30,000 bounces of
  `model_runs_native`; the list then has 35 entries, the largest block 150,354,901 gaps 3. `py/model.py far` run for
  1,600 s: no stuck pattern and no halt to about 10^106 bounces (list of 439 entries, first blocks of 105 digits;
  heuristic, since its extrapolations are only re-checked over one period). So no stuck node has been met by any
  run of the model.

## Why the rules were not completed (12 November)

Every uncovered stop pattern tried (leading gaps up to 9, three deep, 840 cases) makes the machine come back in the
normal or special return mode, or halt; none leaves the picture. But they are not a short table: some are further
passable tokens (2, 2 is passed and becomes 3, 0, 3), and a cell-level search for a complete decision tree does not
close at depth 16. Completing the gap-level model needs a second layer of sweep rules; an invariant that keeps the
run inside the covered patterns is not known.

## Open

Halting: whether the counter ever reaches the gaps (0, 0, 0) or (4, 0), or a pattern outside the model. Like the
other base-3 counters this looks Collatz-like; nothing suggests a halt.

## Reproduce

```sh
tools/c/tokrun 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD 20000000000 c=1110,s=111111 R 2000     # the list at right extensions
python3 holdouts/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/py/rules.py > holdouts/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/lean/Rules.lean
python3 holdouts/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/py/counter.py      # the pieces in lean/Counter.lean
gcc -O2 -o gapdump holdouts/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/c/gapdump.c && ./gapdump 20000000000 > m2g.txt
python3 holdouts/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/py/model.py check m2g.txt
python3 holdouts/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/py/model.py far 870
. /etc/profile.d/lean.sh && holdouts/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/lean/check.sh
```

## Long accelerated run (16 November 2026)

**No halt in the first 2.16·10^37 steps** (trusted, bounded): step 21,622,797,242,713,355,695,099,328,749,058,417,170,
which is 4.02·10^18 bounces, with 38 digits at the end. No step of this run is extrapolated, unlike the heuristic
10^89-bounce run of `py/model.py far`. It is a second, independent model: it does not use the gap counter's
rules or the hybrid model.

- `py/digits.py`: an exact model at the sample points of `cfg` (one per bounce). It reads the tape **mirrored**
  and reuses the generic window engine of `holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/digits.py`
  (class `Spec`) on the mirror machine `1LB0LF_1RC1LF_1LA0RD_0RC0LE_1RD---_0LC0LD`, with the sample changed to
  the head on 0 with `1 1 1` and blank tape to its right. Runs are runs of gaps 3. The walls are T2 = gaps 1 1 1,
  T1 = gap 1 and T0 = gap 5 (ternary digits 2, 1, 0; the borrow passes T0), and any other block becomes a wall of
  its own name. Each bounce is a **symbolic run of the machine** (`tools/py/bbtools/symtm.py`) on a window around
  the borrow chain, with long runs as variables. So the uncovered stop patterns of "Why the rules were not
  completed" are not needed: every window shape that comes up is run by the machine itself.
- `py/accel.py`: that holdout's `py/macro4.py` (hierarchical macros, cycle skips only within classes).
- Checks: `python3 py/digits.py check DUMP` against `c/gapdump` (`./gapdump 1000000000`): all 29,691 bounces up to
  10^9 steps agree exactly, gap lists and step counts. `python3 py/accel.py test DUMP 1000000`: macros and 17
  cycle skips agree with single bounces over 1.07·10^6 bounces.
- The run (`python3 py/accel.py run DUMP 1800 CKPT.pkl`, from the last sample of `./gapdump 3000000`) never
  stopped: no symbolic rule halted (E reading 1), needed a case split or failed to parse. It is slower than the
  other machines' runs: 1.7·10^6 macros were derived, and only 8,470 macro applications were made, because most
  macro keys did not recur. End state: `/mnt/project-files/halt-hunt/f06left/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD_state_2.16e37.pkl`.

## One counter with three other holdouts, to 10^640 steps (9 December 2026)

This machine runs the nested ternary counter of `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD`
(section of 9 December in its [README](../1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/README.md)); the scripts and data are in that folder.

**The tie, proved in Lean.** This table is the table of `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` (bbchallenge
id 49413) with its states mapped (mirror, A->E, B->D, C->C, D->A, E->B, F->F). `lean/Tie.lean` (written by
`holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/tie_lean.py`, with a copy of that machine's `Machine.lean` and `Chain.lean` under `lean/P49413/`)
proves the map transition by transition (`is_tie`), carries any number of steps across (`tie_steps`), and proves
`halts_iff`: this machine halts from blank tape exactly when that table halts from blank tape started in state
D. `tie_sample` maps that machine's samples to this one's (state D), and `sweepZ` and `sweepO`
carry over the counter rule, proved for any number of carry digits. `lean/check.sh` prints ALL CHECKED. This is not
an equivalence of two holdouts: the four holdouts of this counter are that one table started in four different
states (A, C, D and E), and these are different runs, so settling one settles no other.

**The digit model is exact here.** `CMACH=c3 python3 py/cdigits.py check 3e7` (in that folder) compares every
sample of the direct run with the model, with no mismatch (5,432 sweeps), and `py/directcheck.py` matched the
accelerated state cell for cell at 6.5x10^9 and 4.9x10^10 steps.

**No halt in the first 2.2229x10^640 steps.** The exact accelerator `py/oacc.py`, run under the long-run tool by
`py/lr_oacc.py c3 640`, follows the counter past 10^640 steps (668 digits at the end). On the way it passes
the top-digit collapses between 10^41 and 10^42 and between 10^210 and 10^211. No sweep came near the halting transition. The first sample past each power
of 10 is in `data/c3_oacc_decades_1e640.txt` of that folder. This replaces the region-memo bound of
18 November as the best bound. Halting is still open.

**Next (a fit, not a proof).** The top digit holds 154,792 blocks at 10^640 and loses about 24 per power of 10,
so the next top-digit collapse is near 10^6900.

## Past the second digit's collapse, to 1.1076x10^2000 steps (14 December 2026)

The 9 December forecast (near 10^6900) looked only at the top digit. The second digit drains three times faster and
ran out first. The exact run went on from 10^640 under the long-run tool and **passed that collapse at 7.2081x10^1584
steps without a halt**. The far end read `[0]b1_2 [130844]O [0]O [18571253]T ...`, then `[0]b1_2 [18702098]Z ...`:
the top digit and the third merged. The run reached **1.1076x10^2000 steps** (2,095 digits), the new best bound.

A drain law predicted this collapse from the 10^640 state to within one block of its margin (130,843.3 against
130,844). Plain digit j loses exactly 6·3^j blocks per top-level period. The same law, checked over 1,260 decades of
`1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---`, gives the next collapses ahead: place 2 after about 417,000 more periods
(near 10^101000 steps, margin 9.4 million blocks), then place 1 again (margin 7.9 million). From 10^2001 on, no
collapse of the 120 top digits has a margin below 7.9 million blocks. Run on to the 10^2001 state, the law gives
its digits 1 to 49 exactly. Probes with margins of 0 to 6 blocks did not halt either. Details, scripts and data are in
the section of 14 December of the [shared README](../1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/README.md#past-the-next-collapse-of-the-top-digits-and-every-later-one-by-arithmetic-14-december-2026).

## Many passes at once: 10^2500 steps in Lean (27 December 2026)

This machine is the table of `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` started in state D (`halts_iff`, `lean/Tie.lean`). For that table Lean now proves a fast map of the whole run, far end and
collapses included, and `long_run_D` in `lean/LongBound.lean` of [its folder](../1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB/README.md) proves with compiled code: **no halt in the first 10^2500 steps**
(before: 1.1×10^2000 steps, by a program). A halt needs several neighbouring digits of the counter to run out together. Among the collapses that can be computed ahead, the
smallest digit next to one that runs out has 130,843 gaps, so the odds of a halt are below about 10^-9 (heuristic). Details are in the section with the same title there.

## Pages

- [`pages/holdouts/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/explainer.html`](../../pages/holdouts/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/explainer.html)
- [`pages/holdouts/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/proof-status.html`](../../pages/holdouts/1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD`](../1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F; it is this table started in state C
- [`1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---`](../1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---/README.md): rename A→C, B→A, C→B, D→E, E→F, F→D and exchange left and right; it is this table started in state B, in a mirror
- [`1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB`](../1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB/README.md): rename A→D, B→E, C→C, D→B, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->
