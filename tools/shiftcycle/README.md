# Shifted-cycle detector (10 December 2026)

Busycoq pull requests 143 and 145 (Google DeepMind) close their non-halting proofs with a **shifted cycle**: one
checked run of an accelerated simulator returns to the same configuration with some counts larger and none smaller,
and lemmas show that the run treats every larger count alike and never reads the deep part of the tape. This folder
looks for the same thing on our accelerated simulator rsim, and the Lean side turns any hit into a proof.

## The Lean side: `tools/lean/TM/RSimCycle.lean` (kernel + `native_decide`)

`TM/RSim.lean` already checks rsim's *jumps*: a family `T` whose counts are linear forms, run for one period
symbolically to `shift T`. Its jumps always have a count that shrinks, so they end. `RSimCycle.lean` adds the other case:

- `forever_of_cycle`: if one checked symbolic period takes `T` (counts `a + b·x`, no shrinking variable) to
  `shift T` in at least one step, the run from `T` at any `x` is defined for every length. The symbolic period is
  valid for every `x`, which is PR 143's `shiftK` ("large counts behave alike"); runs the period never reads are
  constants in `T`, which is PR 143's opaque deep part, with no extra lemma.
- `runC` / `cycle_ok`: rsim's run with one more check at each sample point. A period of the recent samples with
  equal signatures and constant count changes, all `≥ 0` and not all `0`, is checked symbolically; if it holds,
  `cycle_ok` gives `¬ Halts δ (blankCfg q0)`. The search is unverified code; only the check matters.
- Test: `tools/lean/Test/Cycle.lean` proves that the bouncer `1RB1LA_1LA1RB` never halts this way.

A hit on a holdout would be a file of three lines: `theorem never : ¬ Halts trans (blankCfg .A) :=
cycle_ok trans .A <fuel> (by native_decide)`.

## The search

- `sweep.py`: Python rsim (copy `holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim.py` next to it) with
  every sample period logged whose counts never shrink (rsim's `tryjump` with `J = None`), as a `longrun` job.
- `CycMain.lean`, `build.sh`: the Lean search compiled to a program, `cyc <machine> <fuel>`. It uses canonical tape
  forms at sample points, so it does not depend on how the Python rope happens to be split.

## Results

- **All 478 open holdouts** (status `open` in `holdouts/*/status.json`): 30 s each of Python rsim, median 2.4·10^10
  steps reached, 203 machines with at least one ordinary jump: **no shifted cycle** (`sweep-20261210.json`). 73
  machines never produced a sample point (no left travel of 48 cells, the sample rule of rsim).
- **The three G08 bouncers named as candidates** (`1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---`,
  `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF`, `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---`): none in either search
  (Python 60 s each; compiled Lean to 6.9·10^5, 3.2·10^9 and 6·10^10 steps). In all three every repeating period
  has a count that shrinks: the first number of the queue, a periodic region being used up, the block that an
  odometer tick consumes. These are counters, and a shifted cycle is a configuration whose small part recurs; a
  counter's small part does not.

Limits: samples are taken only where rsim takes them (the head turns right after travelling at least 48 cells
left), so the 73 machines without sample points were not tested at all; and a period must recur exactly at those
points, with every short run of the tape equal. A loop that repeats for many periods and is then broken by a rare
event (a counter running out far away) is not a shifted cycle, and these searches correctly reject it.
