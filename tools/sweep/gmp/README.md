# gmpmap: one GMP engine for the Lean-proved halts-iff maps

Each machine with a Lean `halts_iff` map has a Python module in `../maps/` (the map transcribed case for case from
the Lean file, checked against the machine). Until now its deep runs used either `../engine.py` (Python) or a
hand-written C port of the same map (`tools/c/redmaps.c`, `doubling_phases.c`, `psq.c`, per-machine `c/` folders),
and every port is one more place where the run can silently differ from the map Lean proved.

`gmpmap` removes the hand port. `gmc.py` compiles the module's **own Python source** (`step`, `accel`, `margin` and
the helpers they call) to a small register bytecode, and `gmpmap.c` runs that bytecode with GMP integers. The C
run and `engine.py` therefore execute the same text; what is left to trust is the compiler and the VM, and
`difftest.py` checks those for every map at once. Adding a machine means writing its Python module, nothing else.

| file | what it is |
|---|---|
| `gmc.py` | the compiler: a map module to `SLUG.gmb` (text bytecode). Supports the Python the modules use (ints, tags, tuples, if/while/for-range, helper functions, nested one-line `def`s, constant dicts, `"%d" % x` labels, `raise Stuck`); anything else is a compile error naming the line. `maps/_cycle.py`'s `cycle_accel` is a VM builtin. `python3 gmc.py --all DIR` compiles every module |
| `gmpmap.c`, `gmpdecl.h` | the engine. `run` (resume, iterate, checkpoint), `orbit` (trace), `eval` (apply step/accel/margin to given states), `check` (longrun `--verify`), `info`. Numbers that fit a machine word stay machine words; larger ones are shared, reference-counted GMP integers, as in CPython. Builds with `cc -O2 -o gmpmap gmpmap.c -l:libgmp.so.10` (uses `gmp.h` if installed, else `gmpdecl.h`) |
| `difftest.py` | gmpmap against the Python module, per map: the orbit with and without `accel` (each state, label and step count), `step`/`accel`/`margin` on 3,000 random and 500 orbit states (including states outside the domain, where both must raise `Stuck`), and the checkpoint handed over both ways (engine.py K steps then gmpmap K more must equal engine.py 2K, and the reverse) |
| `bench.py` | engine.py for S seconds, then gmpmap to the same n; times and whether the end checkpoints agree |
| `RUNS.md` | the long runs of 10 December 2026 (TECHNIQUES.md follow-up 5): which proved maps were run, how far, and why the others were not |
| `huntq/` | one background longrun job that rotates slices across many maps (the board's orbit entries); see `huntq/README.md` |
| `gmpjob.py` | registers a run with the project's `longrun` tool (src = gmpmap.c, gmpdecl.h, SLUG.gmb; build, run, verify commands; optional seed checkpoint) |

## Same checkpoint as engine.py

`gmpmap run` reads and writes engine.py's JSON checkpoint (`n`, `state`, `labels`, `closest`, `closest_at`,
`result`, `seconds`, `max_bits`), so the two engines continue each other's runs; `difftest.py` tests exactly that.
The November sweep's checkpoints in `/mnt/project-files/map-sweep/ckpt/m_*.json` load as they are (3 MB states
included). Under `longrun` (`LR_CKPT` set) the checkpoint is `$LR_CKPT/SLUG.json`, written atomically every 120 s,
with a `PROGRESS` line; SIGTERM saves and exits; the exit code is 0 only when the run is finished (halt, `Stuck`,
or the `--steps` / `--seconds` / `--bits` target).

```
python3 tools/sweep/gmp/gmc.py m_1RB1RB_1LC0RE_ZZZ1LD_0RA1LB_1RA1LF_0LE1LE rb.gmb
cc -O2 -o gmpmap tools/sweep/gmp/gmpmap.c -l:libgmp.so.10
./gmpmap rb.gmb run --ckpt rb.json --steps 1e6          # resumable; engine.py run ... --ckpt reads rb.json too
./gmpmap rb.gmb orbit 10                                # n, state, label, k (hex)
python3 tools/sweep/gmp/difftest.py                     # all maps, about 6 minutes
python3 tools/sweep/gmp/gmpjob.py m_... --steps 1e9 --owner "<thread>" [--seed /mnt/project-files/map-sweep/ckpt/m_....json]
```

## Results (6 December 2026)

**Difftest: 0 mismatches on all 37 maps** (`difftest.py --seconds 10`): 20,000 orbit iterations per map with
`accel` and again with plain `step` where they differ (fewer where Python's plain step is slow), 3,500 to 10,500
evaluations of step/accel/margin per map, and the checkpoint hand-over both ways. For
1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE about 400 random states are left out of the `step` comparison because
its literal inner loop runs over a random 400-bit number (Python is given 0.25 s per state).

New module `m_1RB1LF_0RC1RD_1LA1LD_1LE0RA_ZZZ1LC_0LA1LA.py` (Lean `mapc` of Map.lean) moves the last
`redmaps.c` map onto the shared modules; its first 30,000 states equal `redmaps mapc`'s trace, which
`crosscheck/lean-ports/redmaps_lean.py` had checked against Lean.

**longrun**: the job `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA-gmpmap-selftest` (made by `gmpjob.py`, 150 s of
the map) ran as two chunks: the first was stopped by the wrapper's SIGTERM at its deadline, saved and was
published; the second restored that generation, passed `check`, resumed and finished DONE (3.76 million steps,
1.15-million-bit numbers, no halt).

**Speed** (`bench.py --seconds 20`: engine.py runs 20 s from START, gmpmap repeats the same work; the end
checkpoints are identical for every map):

| machine | n reached by engine.py in 20s | bits | gmpmap time | speed-up | end states |
|---|---|---|---|---|---|
| 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD | ~1e893 | 2969 | 5.91s | 3.4x | same |
| 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA | ~1e68620 | 227952 | 6.01s | 3.4x | same |
| 1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE | ~1e71169 | 236422 | 5.85s | 3.4x | same |
| 1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE | 526848 | 175327 | 3.95s | 5.1x | same |
| 1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE | ~1e1103 | 3666 | 12.49s | 1.6x | same |
| 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA | 221440 | 85996 | 3.39s | 5.9x | same |
| 1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA | 30733184 | 27 | 8.84s | 2.3x | same |
| 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB | 382208 | 80142 | 12.69s | 1.6x | same |
| 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC | 614016 | 123475 | 5.04s | 4.0x | same |
| 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD | 2232252185 | 18 | 1.06s | 19.0x | same |
| 1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA | 242048 | 332862 | 3.83s | 5.2x | same |
| 1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB | 395200 | 231099 | 3.97s | 5.1x | same |
| 1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB | 377408 | 151483 | 6.85s | 2.9x | same |
| 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE | 612864 | 123244 | 5.30s | 3.8x | same |
| 1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD | 565568 | 266233 | 13.27s | 1.5x | same |
| 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA | 531136 | 310357 | 6.30s | 3.2x | same |
| 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC | 12302487941 | 18 | 0.97s | 20.8x | same |
| 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE | 168512 | 112636 | 3.31s | 6.1x | same |
| 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD | ~1e929 | 3086 | 10.02s | 2.0x | same |
| 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC | 1087936 | 451539 | 20.94s | 1.0x | same |
| 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE | 28040064 | 24 | 9.08s | 2.2x | same |
| 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA | 667648 | 204416 | 5.00s | 4.0x | same |
| 1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE | 15317760 | 24 | 15.21s | 1.3x | same |
| 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC | 38267264 | 24 | 8.05s | 2.5x | same |
| 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA | 672128 | 393174 | 11.66s | 1.7x | same |
| 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE | 1211776 | 371343 | 16.25s | 1.2x | same |
| 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD | 1297216 | 397727 | 16.00s | 1.3x | same |
| 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA | 658176 | 385011 | 10.97s | 1.8x | same |
| 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE | 27011520 | 24 | 9.02s | 2.2x | same |
| 1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE | 28575552 | 23 | 9.14s | 2.2x | same |
| 1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE | 28461056 | 23 | 11.18s | 1.8x | same |
| 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE | 1736256 | 378377 | 16.20s | 1.2x | same |
| 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE | 177792 | 118675 | 2.10s | 9.5x | same |
| 1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF | 375296 | 219491 | 3.92s | 5.1x | same |
| 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE | 1901410295 | 18 | 0.87s | 23.1x | same |
| 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB | ~1e859 | 2855 | 6.06s | 3.3x | same |
| 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD | 26091904 | 23 | 9.57s | 2.1x | same |

The gain is largest where engine.py spends its time in Python rather than GMP: the frame maps with
`cycle_accel` (about 20 times) and the maps with many small steps. Where the numbers have hundreds of thousands
of bits both engines do the same GMP operations, and the gain (1 to 6 times) comes from not allocating a new
integer for every intermediate value. A hand-written port that fuses operations (redmaps.c computes `i - j` once
where the module tests `i == j`, `i + 1 == j`, `j + 2 <= i`) is still 2 to 4 times faster on those maps; the
price of that speed is the port itself.

Three parity-3/2 walks (1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA, 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA,
1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC) were taken to 4.3·10^9 steps by `../residue.py`, which does K steps at
once by divide and conquer; for those, residue.py is still the tool for depth, and gmpmap the tool for checking.
