# rsys: reduced systems in one format, one runner, shared screens

Every decoded holdout ends with a *reduced system*: a rule `T` on a mode, a few counters and a few stacks of
numbers (DeepMind's stack reductions, our Lean event and phase maps, era maps, Collatz-like maps). Until now each
thread wrote its own script for its own `T`. `rsys` is one JSON format for all of them ([SPEC.md](SPEC.md)) and one
runner with screens that work on any file in it.

```
python3 tools/rsys/rsys.py check    FILE...          # schema, names, halt doors, Lean coverage
python3 tools/rsys/rsys.py run      FILE -n 1e6      # exact run; self-loop drains jumped in closed form
python3 tools/rsys/rsys.py validate FILE -n 2000     # against the Turing machine, cell for cell, via "tape"
python3 tools/rsys/rsys.py cycles   FILE             # N1: translated cycles, proved for all k
python3 tools/rsys/rsys.py absint   FILE -T 12 -m 12 # N3 / N2-lite: abstract reachability of the halt doors
python3 tools/rsys/rsys.py canon    FILE             # canonical form and hash (equivalence screening)
python3 tools/rsys/test_rsys.py                      # tests
```

| file | what it is |
|---|---|
| `SPEC.md` | the format, draft 0.1 |
| `rsys.py` | loader, runner, validator, screens; importable (`load`, `System.step`, `Runner`, `find_cycles`, `absint`, `canon`) |
| `from_sweep_maps.py` | converts the Lean-proved map modules of `tools/sweep/maps/` and checks each conversion against the module's own `step` |
| `screen.py` | runs `cycles` and four `absint` settings on many files, one JSON line per result |
| `leanmaps/` | 18 converted Lean-proved maps (below) |
| `examples/` | `antihydra-sweep` (a tape-validated system with step counts), `antihydra` (the 2-counter map), `shield-toy` (a positive control for `absint`) |
| `test_rsys.py` | acceleration = plain run, cycle found and rejected, residue shield found, abstraction stays sound on a halting system, transducers, tape encoding, validation catches a wrong rule, canonical form ignores renaming |

## What the runner does

- **run**: exact big integers, first-match rules (or `"order": "unique"`, checked on every step). A rule that loops
  on its own mode and adds constants to counters, with linear guards, is applied K times at once; K is computed
  exactly, also against every earlier rule of the mode, and the step count is summed in closed form (polynomial
  steps up to degree 3). Example: `antihydra-sweep` runs 2,000 rule applications for about 10^177 sweeps with the
  exact step count (10^354 steps) in a fraction of a second; with `--no-accel` it gives the same totals on short runs
  (checked in the tests).
- **validate**: runs `T` and the machine side by side, from blank tape when `init_steps` is given. With a rule's
  `steps` it runs exactly that many machine steps and compares the whole tape; without, it searches for the encoded
  tape within a budget and records how many steps it took, then **fits a step formula** (affine, then quadratic)
  per rule. `antihydra-sweep`'s step counts `11 + 2b`, `22 + 2b + 2p`, `16 + 2b` came from this fit and were then
  checked exactly for 2,000 rules (2,176,244 machine steps).
- **cycles (N1)**: looks for configurations of the same shape whose difference `delta` repeats, then runs the
  rule sequence on counts that are polynomials in k and checks every guard for all k ≥ 0, including the failure of
  earlier rules under first-match order. Floor division and remainders are followed when the k-part is divisible.
- **absint (N3, N2-lite)**: counts are exact below T and known mod m above; a stack is its top k abstract elements
  plus the set of abstract values that can lie below. Sound for first-match order, default-filled stacks and
  transducers. `proves_no_halt` only when the reachable set is closed and has no enabled halt door, no possible gap
  and no evaluation error.

## First results: the 18 converted Lean-proved maps

`from_sweep_maps.py` converted 18 of the 36 modules of `tools/sweep/maps/`: every one whose `step` is plain
integer case analysis. Each conversion was checked against the module's own `step` for 20,000 states (same
states, same halts, same `Stuck` points). The other 18 use string-valued fields or helper functions and need a
hand conversion.

Screens (`screen.py`, 4 December 2026): `cycles` for 20,000 rules, and `absint` with (T, m) = (8, 8), (12, 12),
(16, 24), (8, 32).

| machine | modes, counters, rules | kind | N1 cycles | absint |
|---|---|---|---|---|
| 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD | 1, 3, 6 | subtractive-3x | none | halt door reachable at all 4 settings |
| 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA | 1, 3, 12 | parity-3/2 | none | reachable |
| 1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE | 1, 3, 4 | parity-3/2 | none | reachable |
| 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB | 1, 2, 8 | power-of-3 | none | reachable |
| 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD | 8, 3, 78 | frame | none | reachable |
| 1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB | 1, 2, 5 | reset-table | none | reachable |
| 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE | 1, 2, 5 | power-of-2 | none | reachable |
| 1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD | 1, 2, 5 | power-of-2 | none | reachable |
| 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC | 6, 3, 30 | frame | none | reachable |
| 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE | 3, 3, 17 | frame | none | reachable |
| 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC | 1, 3, 5 | doubling-mod | none | reachable |
| 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA | 1, 2, 4 | parity-3/2 (Antihydra) | none | reachable |
| 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE | 3, 3, 18 | frame | none | reachable |
| 1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE | 3, 3, 20 | frame | none | reachable |
| 1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE | 3, 3, 23 | frame | none | reachable |
| 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE | 1, 2, 5 | subtractive-3x | none | reachable (also possible gaps: the Lean domain's edge) |
| 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE | 11, 3, 66 | frame | none | reachable |
| 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD | 2, 3, 16 | frame | none | reachable |

This is the expected answer for Collatz-like maps: no translated cycle in 20,000 rules and no residue shield with
moduli up to 32 that keeps every halting case away. It is a negative result to record (it rules out the cheap N1
and N3 arguments at the reduced level for all 18), not a surprise.

## Next

- A stack system from a DeepMind `HasStackReduction` file with a tape encoding, validated against the machine.
- Hand conversion of the other 18 Lean maps (string-valued fields become modes).
- Cycles through drains whose length grows with k (two-parameter symbolic runs), so that N1 sees era-level cycles
  without hand-written `repeat` rules.
