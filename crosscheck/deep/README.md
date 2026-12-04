# Cross-check of the deep no-halt bounds (December 2026)

About 400 claims of the form "no halt in the first N steps" with N past 10^13 rest on one accelerated simulator each
(`tools/py/bbtools/rleaccel*.py`, `tools/c/rleaccel.cpp`, `tools/py/bbtools/regaccel.py`), and 71 more on the
checked simulator `tools/lean/TM/RSim.lean`, evaluated with compiled code. A silent bug in one engine would make
many page claims wrong at once. This folder checks the runs that `holdouts/accel_runs.json` and
`holdouts/regaccel.json` record against a second implementation. It does not compare depths. It compares **the exact
configuration** (state, head position, every cell of the tape) **at the exact same step count**, at about 60 points
along each run.

## Result

Running (4 December 2026): the 317 recorded runs are being compared by three `longrun` jobs (`deep-crosscheck-0..2`). So far no point disagrees. The first two runs agree at all 66 points: `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` (`rleaccel_rec.py`, up to 10^99,892 steps) and `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` (`rleaccel_rec.py` with Collatz rules, up to 10^116,015 steps, past that machine's Lean bound of 10^95,200). This section gets the full table when the jobs finish.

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
