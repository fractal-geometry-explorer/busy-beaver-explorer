# Jump finder for the converted reductions

The programs `holdouts/MACHINE/outside/dm_map.lean` take one macro step at a time. This tool runs the same step
function, but watches for a block of moves that repeats, works out what the block does to any numbers, and then does all
its repetitions at once. Results for the machines that have a program: [`RESULTS.md`](RESULTS.md).

```sh
python3 tools/outside/jump/run.py 60 -j 4 MACHINE...    # build, run 60 seconds, record in results.json
python3 tools/outside/jump/run.py --table               # write RESULTS.md
python3 tools/outside/jump/check.py -j 4 MACHINE...     # compare jump landings with Lean's own run
python3 tools/outside/jump/build.py MACHINE ./jump      # only build; then ./jump --seconds 60 --rules FILE
```

It needs Lean (`LEAN`, default `/opt/lean-4.34.0/bin/lean`), g++ and GMP (`libgmp-dev`).

## How it works

1. **The step function is not rewritten.** Lean compiles `dm_map.lean` to C. `build.py` takes the functions that `dmStep`
   needs out of that C file and compiles them against `rt.h`, a small stand-in for Lean's runtime.
2. **Lists are kept folded.** Equal neighbours in a list are one cell with a count, and so are repeated blocks of up to
   three cells. A run of a million equal entries is one cell.
3. **Finding a cycle.** After each move the shape of the state is hashed: which cells, but not how long. A shape that
   comes back after the same number of moves twice is tried as a cycle.
4. **Proving it.** The cycle's moves are done once more on symbols: every number is `m*y + r` with `y` unknown, and list
   entries below the part that was looked at stay unknown. Each comparison that the step function makes becomes a
   condition on the `y`. If the state comes back in the same shape with every number a linear function of the old ones,
   the result is a rule: conditions, and a map `y -> A y + b`.
5. **Using it.** For a rule that adds constants, the number of rounds is read off from the condition that runs out first.
   Other linear maps are applied by repeated squaring as long as the conditions are sure to hold.
6. **Rules inside rules.** A cycle may itself contain jumps by rules that add constants. RESULTS.md gives this as nesting.

A cycle whose conditions never run out would be a proof that the program never stops; it is reported as `never halts`.

## What the results rest on

The program is C++ and the rules are not checked by a proof assistant. What was compared:

- `check.py`: the states after the jumps, with their exact number of single steps, against the function compiled by Lean
  and run on Lean's runtime. It also compares the plain run at 10, 100 and 1,000 steps.
- during every recorded run, the first jumps and the first uses of each rule are repeated by single steps (`checked`).
- on 25 December 2026 `check.py` compared 53,295 states on all 290 programs and the recorded runs repeated 60,315 jumps;
  nothing disagreed. 70 programs have no jump within the first million steps, so there only the plain steps were compared.
- jumps too long to repeat are covered only by the proof on symbols.

The programs themselves are tested against the Turing machines, not proved (see [`../README.md`](../README.md)).

## Limits

- Where the state is a list of unrelated run lengths, one jump passes one run. That is no more than a run-length
  simulator does, so these machines gain a constant factor only.
  For 29 of them [`tools/tapememo`](../../tapememo/README.md) goes much further.
- Without jumps the tool is somewhat slower than the plain Lean program, because it watches for cycles and folds lists.
- Two runs ended early because one move used more memory than the tool allows (last column of `RESULTS.md`).
- A rule with multiplication cannot be used inside another cycle.
- Some step functions read their whole stack at every step. They make fewer than 100,000 moves a second here as in Lean.
- Which cycles are found first decides which rules are possible later. `run.py` tries four sets of options for this.

## Files

`jump.cpp` the engine, `rt.h` the runtime stand-in, `build.py`, `run.py`, `check.py`, `table.py`, `results.json`,
`RESULTS.md`.
