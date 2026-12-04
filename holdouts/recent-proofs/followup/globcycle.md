# Whole-tape translated cycles in the run-length block model (4 December 2026)

Idea 1 of `STACK_REDUCTION_TO_DECISION.md` (non-halting branch N1): run a holdout in a reduced model and look for a
state that comes back with the same shape and every count shifted by a fixed vector. Two of DeepMind's decided machines
closed this way (`1RB1RA_1RC1LB_1LD0RA_1LA0LE_---0LF_0RC0LB` after 38,379 reduced steps, PR 125 after 666,924).

## Tool

[`tools/py/bbtools/globcycle.py`](../../../tools/py/bbtools/globcycle.py). `GlobSim` runs `rleaccel_rec.RecSim`
unchanged (block size, back window, all local rules and jumps) and adds a whole-tape check:

- at sample points (head facing the blank end, or also at every turn) the whole tape is keyed by its block symbols;
- for a key seen at least three times it looks for a period p (up to 7 returns) with the same change of every run
  length over two consecutive periods;
- it proves one period by `RecSim.try_prove` with the window set to the whole tape, stopping at the p-th return of the
  shape. Each length's minimum is its value at the start of the cycle. That is enough for a non-halting verdict, and
  it lets earlier rules with large minimums apply symbolically;
- a proved rule with no shrinking length repeats forever. `verify_hit` replays the rule's own prediction
  (start + deltas, exact step polynomial) with plain macro steps and no rules;
- a one-parameter variant (`C(n) -> C(n+1)`: every growing length `c_v + a_v n`, one proof variable, split as
  `M w + r` when an inner rule needs a residue) is tried when the same change has held for four periods.

## Validation

- `1RB1RA_1RC1LB_1LD0RA_1LA0LE_---0LF_0RC0LB` (busycoq `CubicMachines.v` TM41, never halts) is caught at K = 1
  in about 18 s. B faces the blank end of `1^x`, with x = 2 (mod 4) and x >= 153,610, and the run reaches `1^(x+24)`.
  Checked by plain simulation for x = 30, 1,002 and 153,610.
- PR 125's machine `1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA` and the SOBCv10 machine
  `1RB0LE_1RC---_0RD0RB_1RE0LA_1RF0LF_1LD1RF` are out of reach: run-length blocks don't compress them (about
  10^7.5 steps after 150 s at K = 1 to 4).

## Sweep

All 494 machines the repository does not mark as decided were run twice for 45 s each: once at the block setting
recorded in `accel_runs.json` (default K = 2) with edge sampling, and once at K = 1 with turn sampling, for 989 runs
in all ([`globcycle-sweep.tsv`](globcycle-sweep.tsv)). **No open holdout closes this way.** The only verified hit is
the control machine.

The first version reported two hits. Both were false:
`1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` (K = 4b) and `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` (K = 4b).
In both, the proved rule was a one-cycle Collatz rule of `rleaccel_rec` (x1 = 4w ends at x0 + 3w + c, w + c'),
whose `deltas` field is not the change of the lengths. Fixed: such rules are never taken as "forever", and
`verify_hit` now checks the rule's prediction. The old check replayed only one observed period, so it could not
catch this. Plain simulation confirms that the first machine leaves the claimed orbit.

## What the candidates are

224 machines produced candidate shapes whose proof failed (mostly "too long": the symbolic replay does not come back to
the shape). A 30 s rerun with 24 occurrences kept per shape found 38 machines in which a whole-tape shape repeats
with a constant change 5 to 23 times.

- In all but two, some length shrinks: that is a drain inside a larger counter, not a cycle.
- The other two are `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` (K = 2) and
  `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` (K = 2b2). There every length grows linearly for a while, for example
  by (27, 90, 81, 18) per return. Then the phase ends and a new one starts with a longer period and larger changes:
  (27, 90, 81, 18) every ~3,600 macro steps, then (198, 675, 648, 189, 18) every ~27,900, then
  (1710, 5715, 5184, 1197, 18) every ~222,900. That is a nested (about 8x) counter, not a translated cycle. The
  one-parameter prover correctly fails on it.

So the open holdouts that `rleaccel_rec` compresses do not end in a whole-tape translated cycle within these runs. The
remaining route for N1 is a reduced model that compresses better than run-length blocks, such as the per-machine
stack reductions.
