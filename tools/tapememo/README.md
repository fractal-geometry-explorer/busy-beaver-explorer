# Tape memo: remember what whole stretches of tape do

An exact simulator for the machines on which the [jump finder](../outside/jump/README.md) gains little. It needs only the
transition table, no reduction. Results: [`RESULTS.md`](RESULTS.md).

```sh
g++ -O2 -std=c++20 -o tapememo tools/tapememo/tapememo.cpp -lgmp
./tapememo 1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA --seconds 10 --budget 3000 --tape   # about 10^290 steps
./tapememo MACHINE --stop 1000000000000000000001 --tape                                  # the tape at exactly that step
python3 tools/tapememo/run.py 60 -j 4 MACHINE...    # tries three sizes of a round, records in results.json
python3 tools/tapememo/table.py                     # writes RESULTS.md
python3 tools/tapememo/check.py MACHINE...          # comparisons, see below
```

## How it works

1. **The tape is a binary tree** over blocks of 8 cells. Equal pieces are the same node.
2. **A run through a node is remembered**: node, side and state on entry give the new node, side and state on exit, and
   the exact number of steps. Time is not part of the key. (Remembering squares of space *and* time, as Hashlife does,
   was tried first and gave next to nothing: the stretches of tape come back, but not at matching times.)
3. **The tree is rebuilt after every round.** For a counter, the border between two digits should be deeper in the tree
   the more often the head crosses it; then one increment of a high digit is one step of a node near the root. The
   crossing rates of the last round are computed exactly from the remembered runs, and rarely crossed borders go near the
   root. With a balanced tree a counter would gain only a square root.
4. **Repeated words are folded** (up to 7 blocks), so a run of n equal words costs about log n nodes, and the tape may be
   any length.
5. A round may end with the head anywhere, so no work is thrown away. Step counts are exact up to 2^16384.

An undefined transition ends the run with `halts` and the exact step. `never halts` means that the head stays inside one
block for ever; other loops are not looked for.

[`tools/c/treememo.cpp`](../c/treememo.cpp), written earlier for `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`, has ideas 1 to 3.
New here: folded words, no limit of 32,768 cells, counts beyond 10^38, and crossing rates down to 10^-4900. The old program
stops gaining near 10^39 because it treats all rates below 10^-30 as equal.

## Checks

- The 4-state and 5-state champions stop at the known steps (106 and 47,176,869 before the halting step).
- `check.py`, on the 159 machines of `low_gain.txt` (25 December 2026): 53,023 tapes after small rounds, up to 10^9 steps, are the
  same as in a plain simulation from blank tape; and 118 tapes at given steps between 10^12 and 10^100 are the same with blocks
  of 5 and of 8 cells, whose trees have no node in common.
  Repeated on the 48 machines it helps after a change to how crossings are counted: 2,107 and 188 tapes, all the same.
- Three tapes printed by the older `treememo.cpp`, at steps between 4·10^19 and 2.6·10^37, are the same here at the same step.
- The program is tested, not proved.

## When it helps

It helps when the tape stays short, so that few different stretches exist: counters, nested or side by side. When the tape grows
like the square root of the time and is irregular, almost every stretch is new.

## What limits the deepest runs

A run that reaches 10^200 steps in the first second often needs minutes for the next 10^20. The tape then holds an irregular
word, and every carry of the slowest counter starts a new climb through all smaller time scales on contents not seen before.
A climb costs about 50 rounds. Other round sizes, more memory, finer or coarser crossing rates and growing rounds were tried
and changed little.
