# Outside reductions, copied into the machines' folders

Everything other people have published about a holdout, next to the machine it is about.

| In each machine's folder | What it is |
|---|---|
| `OUTSIDE.md` | DeepMind's reduction (their description and proved rules), busycoq theorems, other repositories, wiki, tracker, and what was used here. All 608 machines. |
| `outside/dm_map.lean` | DeepMind's reduction as a plain Lean 4 program, without Mathlib. 290 machines. |
| `counters/` (here) | 16 more reductions whose step rules are only inside the proofs, written out by hand as programs: two maps on pairs of binary counters (5 machines), one odometer (9 machines), and one odometer whose digits also multiply (2 machines, `multiplier.py`, with our own jump and exact step counts). |
| `halt_shapes/` (here) | Tapes that DeepMind proves halting, as short shapes, for 321 machines, and how close each run comes to them. Compared with our near misses in [`holdouts/HALT_SHAPES.md`](../../holdouts/HALT_SHAPES.md). |
| `jump/` (here) | A jump finder for the 290 programs: it finds blocks of moves that repeat, proves what they do, and applies them many times at once. How far each program gets: [`jump/RESULTS.md`](jump/RESULTS.md). |

Which reductions are still not run or used: [`holdouts/OUTSIDE_USAGE.md`](../../holdouts/OUTSIDE_USAGE.md).

## Using a machine's reduction

```sh
lean holdouts/MACHINE/outside/dm_map.lean               # first 20 states, then the tapes they stand for (lines "C ...")
python3 tools/outside/run_maps.py 200 -j 3 MACHINE...   # compile and run it for 200 seconds, record in runs.json
python3 tools/outside/check_maps.py MACHINE...          # compare its tapes with the machine's own run
python3 tools/outside/jump/run.py 60 MACHINE...         # the same program with jumps, usually much deeper
```

A copy is **tested, not proved**: its tapes are compared, in order, with the direct run from blank tape. The proof is in
DeepMind's file, linked from `OUTSIDE.md`. In a program made from quoted rules, a stop can also mean that a rule is
missing; in one made from their step function it means the machine halts. No run stopped on their step functions.

```sh
python3 tools/outside/counters/run.py check             # every rule against direct runs, about a minute and a half; name machines to check only those
python3 tools/outside/counters/run.py run 60 MACHINE    # uses gmpy2 if it is installed (much faster for the pairs of counters)
```

## What does not run yet, and why

- Most of the segmented and stack reductions that have no program prove that some next state exists, case by case. Their
  named rules leave out cases, so a program made from the rules stops after 1 to 40 tapes.
- Eight files (`stepInt`) have a step function for one sweep over the tape only, not for the turn at its end.
- Three odometers stopped at the word 11, for which DeepMind's file has no rule. They run since 25 December 2026: the
  word opens a second mode (`1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF`, `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---`) or
  pushes other tokens (`1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF`). For these three
  `holdouts/1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/c/toksim.cpp` gets much deeper, because it handles whole rounds.

These programs would not be deep. A segmented or stack reduction that was converted makes 10^8 to 10^9 macro steps a minute,
and each one is a single run of equal cells, or less. That is as fast as our run-length simulators, no faster.

## Files

- `dm_extract.py`, `prelude.lean`, `main.lean`: make `outside/dm_map.lean` from a checkout of google-deepmind/cryptids.
- `check_maps.py`: the comparison. For the maps with few, very large tapes, `find_tapes.c` searches 6 billion steps.
- `run_maps.py`, `runs.json`: native runs.
- `folders.py`, `sources.json`: write `OUTSIDE.md`. `sources.json` holds the commits read and what was found in each.
- `usage.py`: writes `holdouts/OUTSIDE_USAGE.md`.
- `maps.json`: which function or rules each program uses, and how many of its tapes were matched. `files`: only these files
  were read; `code`: start and step written by hand around their function; `start`: a start state found by search, used
  when their start theorem names none or when their rules do not cover it.
- `LICENSE-APACHE`: the licence of DeepMind's files, from which `dm_map.lean` is adapted.

## After DeepMind or busycoq publish more

`SRC` is a folder with checkouts named `dm` (cryptids main), `dm108`, `dm109`, `dm121` (its open pull requests).

```sh
python3 tools/outside/dm_extract.py SRC --new MACHINE   # try a machine that has no program yet
python3 tools/outside/check_maps.py --record MACHINE
python3 tools/outside/halt_shapes/extract.py SRC WORK   # only if their halting statements changed; see its README
python3 tools/outside/folders.py SRC
python3 tools/outside/usage.py
```
