# Sweep transducers from crossing sequences

Learns, from a run of a Turing machine, a one-way finite transducer for each sweep direction, and checks every learned
transition exactly against the machine table. Written for item 21 of the 21 December brainstorm ("F01: periodic
blocks driven by a bounded engine"); the reports are `holdouts/<machine>/TRANSDUCERS.md`, the family summary is
`holdouts/F01_TRANSDUCERS.md`.

## The idea

Cut the run into **sweeps**: a turn is counted when the head moves back more than `H` cells (default 8) from the
furthest point it reached in the current direction. Inside one sweep, record for every cell boundary the list of
states in which the head crosses it, in time order (its *crossing sequence*). For a cell strictly between the two
turning points, the tuple

    (crossing sequence on the near side, symbol before the sweep, symbol after the sweep, crossing sequence on the far side)

is a **tile**. Reading the tiles cell by cell in the direction of the sweep is a run of a one-way (in general
nondeterministic, functional) transducer whose states are crossing sequences: it reads the tape as it was before the
sweep and writes the tape as it is after. This is the classical construction that turns a two-way automaton into a
one-way one (Shepherdson 1959, Hennie 1965); here the crossing sequences are taken from the real run instead of
being enumerated, so the transducer is *learned* from tape snapshots.

**Checking a tile** (`analyze.certify`) is exact and local: enter the cell in the first state of the near-side
sequence, apply the table, and require every exit and re-entry to match the two sequences in order and the final
symbol to be the recorded one. By determinism, any assignment of checked tiles to the cells of a tape segment that
agrees on shared boundaries *is* the machine's run on that segment. So a checked transducer describes a sweep
exactly on every input it accepts, not only on the inputs seen.

In Lean, the last two sentences are `TM.Tiling.path_tileR` and `path_tileL` (`tools/lean/TM/Tiling.lean`), and `leangen.py`
writes the checked transducers of a machine as `lean/Transducers.lean`.

What the tool does **not** do: it learns where sweeps turn (`walls.py`) but does not prove that rule (the turn itself is exact: `xseq` also learns *turn tiles*, lines `C` of its dump, the turning cell with the crossings of the arriving and the leaving sweep, and `analyze.certify_turn` and Lean check them), and it does not prove that the learned transducers are closed (that the run never needs a new
crossing sequence). The second is measured by re-running ten times longer.

## Files

| file | what |
|---|---|
| `xseq.cpp` | simulator; cuts sweeps, collects tiles. `xseq TM STEPS H MINLEN`. `DUMP=1` prints tiles and state names, `PATHS=k` writes every k-th sweep's path to `paths.txt` in the working directory |
| `turns.cpp` | counts turns at the visited ends versus inside the tape. `turns TM STEPS H` |
| `analyze.py` | runs `xseq`, checks every tile against the table, lists the transducer's cycles as block rewrites (`u -> v`) |
| `zones.py` | compresses each sampled sweep path into runs of cycles and glue: the *sweep shape* |
| `haltwin_lib.py` | finds transducer states that would execute the halting instruction if they met the other symbol |
| `walls.py` | learns the turn rule: arriving state plus k cells on each side of the turning cell (`xseq` with `BACK=1 TURNK=k TURNSHOW=k`); reports conflicts and walls |
| `snap.cpp` | prints the whole visited tape at each turn on one side. `snap TM STEPS H L\|R` |
| `shapes.py` | writes each snapshot as blocks with counts (its *shape*), fits each count of the next shape by an exact simple rule, and checks the rules on the turns of a longer run |
| `model_report.py` | the "Counter model" section of a report |
| `report.py` | writes the Markdown report of one machine |
| `kgrams.cpp` | screen: growth of the set of K-cell windows of the tape at turn-detection instants. `kgrams TM STEPS H K`; `DUMPF=file` writes the head-free windows by side |
| `turn_windows.py` | the same window sets from full tapes (slow, for checking). `turn_windows.py TM STEPS K OUT` |
| `sweeps.py` | the run of any machine as two sweep transducers with a window of two cells: `sweeps.py MACHINE table`, `check N` (run-length simulator against direct simulation), `events MAXSTEPS`, `lean` (writes `holdouts/MACHINE/lean/Sweeps.lean` with `halts_iff`: the machine halts from blank tape iff the frame map reaches the halting entry). General form of the script of `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`; run on the ten machines of the coverage pass |
| `closure.py` | is "all windows are seen windows" closed under sweeps and turns? `closure.py TM WINDOWS K [H] [grow]`. Negative for the twin pair, see `holdouts/F01_TRANSDUCERS.md` |
| `leangen.py` | writes `holdouts/<machine>/lean/Transducers.lean`: the transitions, their check against the table by `decide`, and the theorems that every path is the machine's sweep (`tools/lean/TM/Tiling.lean`) |
| `f01_decode.txt` | the 15 F01 machines on route `decode` on 21 December 2026 |

```
g++ -O2 -std=c++17 -o tools/sweep-transducer/xseq tools/sweep-transducer/xseq.cpp
g++ -O2 -o tools/sweep-transducer/turns tools/sweep-transducer/turns.cpp
g++ -O2 -o tools/sweep-transducer/snap tools/sweep-transducer/snap.cpp
python3 tools/sweep-transducer/analyze.py 1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA 30000000
python3 tools/sweep-transducer/report.py  1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA 30000000 > TRANSDUCERS.md
```

A report for 3·10^7 steps takes 10 to 40 seconds; 3·10^8 steps about a minute per machine.

## Window-closure screen on the ten machines of the coverage pass (23 December 2026, negative)

`kgrams TM 1000000000 3 K` and then `closure.py TM WINDOWS K 3`, for K = 8, 12 and 16 cells. The counts are the windows
of the tape at the turns (with the head windows); "fixed" means the same count at 5.12 * 10^8 and at 10^9 steps.
"Closed" asks whether "every window is a seen window" is preserved by all sweeps and excludes the halt.
**No machine closes at any of the three lengths.** The lead machine `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`
(131, 303, 520 windows, fixed, not closed) is in its own README. The sets are small and stable, so the run has a
regular local look; what the windows do not hold is the order and the lengths of the pieces.

| machine | K = 8 | K = 12 | K = 16 | set from 5.12 * 10^8 to 10^9 steps | closed, 8 | closed, 12 | closed, 16 |
|---|---|---|---|---|---|---|---|
| `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` | 170 | 370 | 649 | fixed | no | no | no |
| `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` | 286 | 743 | 1,564 | fixed | no | no | no |
| `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` | 417 | 1,565 | 4,316 | still growing | no | no | no |
| `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` | 289 | 739 | 1,399 | fixed | no | no | no |
| `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` | 236 | 603 | 1,184 | fixed | no | no | no |
| `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---` | 260 | 637 | 1,196 | fixed | no | no | no |
| `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` | 211 | 480 | 856 | fixed | no | no | no |
| `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA` | 165 | 354 | 628 | still growing | no | no | no |
| `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---` | 258 | 581 | 1,021 | fixed | no | no | no |
