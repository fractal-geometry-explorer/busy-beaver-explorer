# Differential tests of the proved maps against the raw machines

Item 21 of the 23 December brainstorm: GoodPair was believed for a long time and turned out false, so every
map that a halts-iff rests on is tested here against a plain simulation of the machine's table. The results
are in [`RESULTS.md`](RESULTS.md) (made by `report.py`), with the coverage of the orbit tier of
`holdouts/one_lemma_away.json` at its end.

These tests can find a wrong statement only where the statement is not what the kernel checked: a map that
was ported by hand, a lemma used outside its hypothesis, a start that is not the one the machine reaches, a
folder whose `check.sh` no longer builds. Where the Lean theorem is exactly the claim, a mismatch is
impossible, and the test then checks the harness. So the value is in the join between the theorem and its
use, and in the negative controls below.

## What is compared

The Lean map itself is evaluated, not a port of it. A spec names the machine, the Lean modules, the lemma,
and three or four Lean functions on a state type:

- `fzCfg s`: the machine configuration that the state stands for;
- `fzNext s`: the state after one map step, or `halt`, or `out` (the map says nothing);
- `fzDom s`: whether the lemma's hypothesis holds at `s`;
- `fzCost s` (optional): the exact number of machine steps the lemma claims for this map step.

`fuzz.py` writes a Lean file that imports the machine's modules and the spec, has Lean compute the states,
and reads each state's tape from the term `fzCfg s` as runs (`blank`, `cons`, `app`, `rep`). A small C
program (`rawcheck.c`) runs the raw transition table, which is read from the machine's name, and is asked
whether its run reaches a given configuration. Two tests:

1. **Orbit.** From the blank tape the raw run must pass through the map's orbit states in order: every one of
   the first 300, then 24 samples per stretch with the stretch growing by a factor of four. It stops at
   10^9 raw steps, at 10^7 map steps, at a halt (which the raw run must then confirm), or when a tape is over
   4,000,000 cells. When the budget ends, the line says how long the raw run had waited for the next sample
   and the longest earlier wait; a wait far out of proportion is listed under "Needs a look".
2. **Fuzz.** 600 perturbed states (numbers nudged, truth values flipped, list entries dropped or doubled, a
   constructor swapped; seeds are the orbit's states and a small exhaustive box). The raw run from `fzCfg s`
   must reach `fzCfg (fzNext s)`, or halt where the map says halt, within 2·10^7 steps, and in `fzCost s`
   steps exactly where the spec has it. States outside the lemma's hypothesis are run too, but only
   counted: the lemma does not speak there, so a difference is not an error.

A state travels either as a list of numbers (the spec has a codec) or, with `STATE = "<Lean type>"`, as the
`Repr` text of a Lean term that the driver elaborates again.

## Outcome (23 December 2026)

No lemma disagreed with its machine. Every flag that came up was traced to the spec or the harness:

- three specs of mine claimed more than the lemma: `reset_130861` left out `1 ≤ x` (the raw run halts from
  `Ph 0 1 false` where the map gives a next state), and `phases_149707` and `orbit_140108` read every `none`
  as a halt where the lemmas prove a halt only for `ps a c` with `c ≤ 1` and for the family state. The specs
  now state the hypotheses, and the reruns agree;
- the states still listed as unconfirmed in `RESULTS.md` have a map step longer than the per-state budget
  (the targets are in the thousands of cells or exponential in a parameter); smaller states of the same
  specs are confirmed.

`pending/round_130046.py` (the round map of `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`) is written but not
run: the driver did not get through its first 100 map steps in 7 minutes.

## Negative controls

`controls/` has the map of `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` with two planted errors. With `c` off
by one only when `a = 37`, the fuzz test reports 2 mismatches and 2 unconfirmed states, and the orbit stops
at map step 97 with a wait of 10^9 steps against 294 before. With every halt replaced by a jump to the
start, the fuzz test reports 5 mismatches. So both tests catch an error, and a rare error is caught by the
fuzz test even where the orbit never meets it.

## Limits

- An orbit matched to map step k says nothing beyond k. Maps with fine steps stop at the 10^7 map-step cap
  well before 10^9 raw steps; maps with huge steps match only a dozen or so states before the budget ends.
- The fuzz test covers small states (parameters summing to at most 3,000 for the seeds).
- A reduction that goes through a second table (a twin or a frame conjugate) is tested on that table; the
  image map between the two tables is not.
- Not covered, with the reason, per entry of the orbit tier:
  - one-direction invariants with no map to run (`not_halts_of_...`): the two anomaly-counter entries, the
    rule-102 bulk, the (1110)^n particle system, the blocks of zeros, the round defect, the base-5 wall
    counters, the 33-rule chunk model;
  - the halts-iff is in Coq, and Lean has only the abstract model: the two binary counters;
  - the map is not computable as written (classical choice): the clock-and-word phase maps
    (`tools/lean/TM/ClockPhase.lean`);
  - twins with rule lemmas only: three of the four machines of the 3-adic phase orbit have `Phase.lean` and
    no map of their own (the map tested is that of `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---`);
  - replay certificates checked by `native_decide`, no map: Q = 3M - 1;
  - maps in several pieces that would need a hand-written composition: the stack map (`descend`, the bottom
    cases and `retAll` on a twin table), the base 31/10 walk, and the two remaining event maps
    (`1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` by certificate tables,
    `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` by a criterion on the raw run);
  - the F05 plan and its start twins: only the visit rule `go_spec` is tested (on the frame-A table, with
    its step count), not the plan's invariant.

## Running

    sudo bash scripts/setup-lean.sh          # once: Lean 4.34.0
    crosscheck/halts-iff-fuzz/one.sh specs/map_74998.py      # builds the modules the spec imports, then tests
    crosscheck/halts-iff-fuzz/run_all.sh specs/*.py          # three at a time, skipping specs with a result
    python3 crosscheck/halts-iff-fuzz/report.py              # RESULTS.md

`FUZZ_ARGS` passes options to `fuzz.py` (`--budget`, `--fuzz`, `--per`, `--dense`, `--cap`, `--seed`). One
spec takes one to five minutes after its modules are built; everything takes about three hours on four cores. A spec
whose map is slow to evaluate sets `ORBIT_KMAX`; `one.sh` stops a spec after 25 minutes (`SPEC_TIMEOUT`).
