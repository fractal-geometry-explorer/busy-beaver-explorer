# Halting shapes from DeepMind's files

DeepMind's reductions contain named statements that some tape halts, for example `step_mD_1_0_halts`. These scripts turn
them into **shapes**: a state, the cell under the head and a few cells on each side, from which the machine halts whatever
else is on the tape. The results are in each machine's `OUTSIDE.md` and, compared with our own near misses, in
[`holdouts/HALT_SHAPES.md`](../../../holdouts/HALT_SHAPES.md).

```sh
python3 tools/outside/halt_shapes/extract.py SRC WORK    # statements -> sampled tapes, 4 minutes, needs lean
python3 tools/outside/halt_shapes/shapes.py SRC WORK     # tapes -> shapes.json, 3 minutes on 4 cores
python3 tools/outside/halt_shapes/page.py                # writes holdouts/HALT_SHAPES.md
python3 tools/outside/folders.py SRC                     # writes every OUTSIDE.md
python3 tools/outside/halt_shapes/check_scan.py          # compares scan.cpp with a plain simulation, 10 seconds
```

`SRC` is described in [`tools/outside/README.md`](../README.md); `WORK` is any empty folder.

## Is a new machine's halt near one of these shapes?

`shapes.json` has, for every machine, the 30 shortest shapes with the closest approach of the blank-tape run. In a shape
`[state, left, head, right]` states are 0 to 5 and both words start at the cell nearest the head. `complete: true` means
that every halt passes one of the machine's shapes, so a simulator has to watch only for them.

`verdicts.json` says for each entry of the "one lemma away" board what the shapes give. It is written by hand. When an
entry with such statements is added or renamed, `page.py --check` names it.

## Limits

- Random arguments (up to 200 tapes for each statement) give only some members of an infinite family.
- Hypotheses that Lean could not decide on a sample were dropped; the direct run then removed the tapes that do not halt.
- 74 of the 777 statements gave no tape, most because they use a definition the converter does not find.
