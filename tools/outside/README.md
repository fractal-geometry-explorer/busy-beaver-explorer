# Outside reductions, copied into the machines' folders

Everything other people have published about a holdout, next to the machine it is about.

| In each machine's folder | What it is |
|---|---|
| `OUTSIDE.md` | DeepMind's reduction (their description and proved rules), busycoq theorems, other repositories, wiki, tracker, and what was used here. All 608 machines. |
| `outside/dm_map.lean` | DeepMind's reduction as a plain Lean 4 program, without Mathlib. 213 machines. |

Which reductions are still not run or used: [`holdouts/OUTSIDE_USAGE.md`](../../holdouts/OUTSIDE_USAGE.md).

## Using a machine's reduction

```sh
lean holdouts/MACHINE/outside/dm_map.lean               # first 20 states, then the tapes they stand for (lines "C ...")
python3 tools/outside/run_maps.py 200 -j 3 MACHINE...   # compile and run it for 200 seconds, record in runs.json
python3 tools/outside/check_maps.py MACHINE...          # compare its tapes with the machine's own run
```

A copy is **tested, not proved**: its tapes are compared, in order, with the direct run from blank tape. The proof is in
DeepMind's file, linked from `OUTSIDE.md`. In a program made from quoted rules, a stop can also mean that a rule is
missing; in one made from their step function it means the machine halts. No run stopped on their step functions.

## Files

- `dm_extract.py`, `prelude.lean`, `main.lean`: make `outside/dm_map.lean` from a checkout of google-deepmind/cryptids.
- `check_maps.py`: the comparison. For the maps with few, very large tapes, `find_tapes.c` searches 6 billion steps.
- `run_maps.py`, `runs.json`: native runs.
- `folders.py`, `sources.json`: write `OUTSIDE.md`. `sources.json` holds the commits read and what was found in each.
- `usage.py`: writes `holdouts/OUTSIDE_USAGE.md`.
- `maps.json`: which function or rules each program uses, and how many of its tapes were matched.
- `LICENSE-APACHE`: the licence of DeepMind's files, from which `dm_map.lean` is adapted.

## After DeepMind or busycoq publish more

`SRC` is a folder with checkouts named `dm` (cryptids main), `dm108`, `dm109`, `dm121` (its open pull requests).

```sh
python3 tools/outside/dm_extract.py SRC --new MACHINE   # try a machine that has no program yet
python3 tools/outside/check_maps.py --record MACHINE
python3 tools/outside/folders.py SRC
python3 tools/outside/usage.py
```
