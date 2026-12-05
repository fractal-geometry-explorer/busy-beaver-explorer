# Cross-check of the deep no-halt bounds (December 2026)

About 400 claims of the form "no halt in the first N steps" with N past 10^13 rest on one accelerated simulator each
(`tools/py/bbtools/rleaccel*.py`, `tools/c/rleaccel.cpp`, `tools/py/bbtools/regaccel.py`), and 71 more on the
checked simulator `tools/lean/TM/RSim.lean`, evaluated with compiled code. A silent bug in one engine would make
many page claims wrong at once. This folder checks the runs that `holdouts/accel_runs.json` and
`holdouts/regaccel.json` record against a second implementation. It does not compare depths. It compares **the exact
configuration** (state, head position, every cell of the tape) **at the exact same step count**, at about 60 points
along each run.

## Result

**No disagreement.** All 317 recorded runs were replayed and compared (three `longrun` jobs, 5 December 2026).
At 9,292 exact step counts the engine's configuration (state, head, whole tape) was compared with the configuration
proved by the Lean simulator, or, below 5·10^10 steps, produced by the direct C simulator. Every one agrees. The
deepest agreeing point is at 10^136,362 steps (`rleaccel_rec.py`).

| Engine | Runs | Runs with an agreeing point | Points | Lean matched every engine point | Agreeing point within 10x of the claim | Deepest agreeing |
|---|---|---|---|---|---|---|
| `rleaccel_auto.py` | 83 | 83 | 4,750 | 35 | 41 | 10^90,208 |
| `regaccel.py` | 129 | 121 | 1,696 | 32 | 5 | 10^101,411 |
| `rleaccel_rec.py` | 30 | 30 | 1,324 | 7 | 9 | 10^136,362 |
| `rleaccel.py` | 19 | 19 | 842 | 5 | 5 | 10^48,459 |
| `rleaccel.cpp` | 54 | 17 | 528 | 6 | 6 | 10^37 |
| `rleaccel_reprobe.py` | 2 | 2 | 152 | 1 | 1 | 10^441 |
| **All** | **317** | **272** | **9,292** | **86** | **67** | **10^136,362** |

What this does and does not cover:

- The time caps (Lean simulator 120 to 600 s, `regaccel.py` replay 300 s) limit the depth. A point the Lean
  simulator did not reach in time is counted as unreached, not as agreeing. 67 runs have an agreeing point within
  a factor 10 of the claimed depth; for the others the check covers the first part of the run only.
- 37 of the 54 `rleaccel.cpp` runs have no compared point: their points lie between 10^11 and 10^24 steps, past
  the direct simulator's 5·10^10 and where the Lean simulator, which has no jump rule for these machines, is slow.
- 8 `regaccel.py` records have no compared point: in 5 the replay ended inside one long region move before its
  first report, in 1 the Lean simulator did not reach the 2 reported points, and in 2 the replay stopped with a
  Python `RecursionError` inside `regaccel.py` in this harness (now reported as an error by `engine_points.py`).
- `regaccel.py` replays stop at the 300 s cap, far below most claims (2 of 129 reached their claim). The points
  they did reach agree.

The per-run table is in [`RESULTS.md`](RESULTS.md), and the raw records in [`results.json`](results.json)
(`report.py` rebuilds both from the `longrun` checkpoints).

## How

1. **A tape hash that ignores the tape format** ([`cfghash.py`](cfghash.py)). Each side of the head is hashed as
   the sum of B^i over its cells i that hold a 1 (nearest cell first, the head's cell first on the right), modulo
   2^127 - 1. Blank cells add nothing. A run of a word repeated n times is hashed in closed form, so a tape with
   counts of 10^200000 hashes in microseconds. Every simulator below converts its own tape (blocks of K cells, a
   back window, a motif tape, a mirrored table, a rope of words) to runs and hashes them the same way.

2. **The checked simulator, stopped at any step count** ([`lean/RSimExact.lean`](lean/RSimExact.lean)). `RSim`
   carries, with every state of its run, a proof `steps δ n start = some (c.den v0)`, but its moves are large: a
   crossing of a whole run, or a jump over many periods. Three cuts make it stop exactly at a target:
   - plain steps are limited to the steps left;
   - a crossing is cut by splitting the run (`mSplitR`/`mSplitL`, a rewrite proved to leave the tape unchanged),
     crossing the first part with the same proved rule, unrolling one period into the buffer and finishing with
     plain steps;
   - a jump is cut to J' of its J periods (`jump_part`, the statement of `jump_ok` that stops r periods early,
     proved by the same induction).

   Everything else is RSim's own code. The file has no `sorry`. `#print axioms` shows only `propext`,
   `Classical.choice` and `Quot.sound`. So the configuration it reports at step N is the one the Lean proof is
   about. Like `check_big.sh`, it trusts the compiled code.
   [`lean/RSimDump.lean`](lean/RSimDump.lean) is the program (`lean/build.sh` builds it; it needs Lean 4.34.0).

3. **The engines, replayed with reports along the way** ([`engine_points.py`](engine_points.py)). Each run is
   replayed exactly as `holdouts/accel_runs.py` documents it (same tool, block size, back window, schedule of
   setting switches, macro step count). The hash is printed after each 1/60 of the run. `rleaccel.cpp` is built
   with a two-option patch applied at build time ([`build_cpp_points.sh`](build_cpp_points.sh); the source in
   `tools/` is unchanged). `regaccel.py` runs with its own loop, so every reported configuration falls between two
   top-level moves. It is capped at 300 s, so its points do not reach the depth of the recorded hour-long runs.

4. **A direct simulator** ([`dsim.c`](dsim.c), about 2·10^8 steps/s, 2 GB tape) gives the hash at the points up to
   5·10^10 steps.

5. [`compare.py`](compare.py) puts the three together for one run. [`batch.py`](batch.py) runs a work list as a
   `longrun` job. Per item, the checked simulator gets 120 to 600 s.

Tests: [`test_rsim_exact.py`](test_rsim_exact.py) compares RSimExact with a direct run at 384 random step counts up
to 3·10^6 steps, and with [`xsim.py`](xsim.py) at 240 random step counts up to 10^10. [`test_engine_points.py`](test_engine_points.py)
compares the engine hashes with a direct run, for every adapter. `xsim.py` is a small third simulator with exact
stops, written first. It shares no code with the others but goes too shallow to be the reference. All of these
tests found no difference.

A match at step N means two programs written separately (one with every move proved) produce the same tape at step
N. A wrong step count, a wrong jump or a wrong rule in either one would show as a mismatch from the first point past
the error.
