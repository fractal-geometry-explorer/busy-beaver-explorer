# Does the regular stretch at one end of the tape ever run out?

A search for a proof, run on all 454 undecided machines of the 608 list on 26 December 2026. **It proved none of
them.** It is weak: it also proved none of 100 listed machines already known never to halt. So a miss says little about
a machine. It does prove small made-up machines, and every "PROVED?" it prints would still need a checked proof.

## The idea

`1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` was proved in Lean by showing that the regular stretch at one end of its
tape never runs out. `tail_search.cpp` tries the same on any machine, with nothing assumed from the simulation except
the starting tape:

1. Run the machine and find a stretch `P^n E` at one end (`P` at most 24 cells, at least 6 copies).
2. Collect every window of `w` cells around the head that can occur, treating the stretch as endless (a closed set of
   windows, `w` from 3 to 24).
3. Follow each way the head can enter the stretch, with only the cells next to the stretch known. Record how many
   cells of the stretch are lost. The stretch may change to another repeating pattern in one pass.
4. Feed what comes back out into step 2 and repeat until nothing changes. If the loss stays limited, the stretch never
   runs out.

The stretch is simulated at one length (540 cells), so a success would still have to be proved for every length.

## Result

| outcome | undecided machines | known never to halt |
|---|---|---|
| machines tried | 454 | 100 |
| with a regular stretch at an end | 336 | 60 |
| windows reach the halt | 278 | 48 |
| loss passes 300 cells | 66 | 9 |
| ran out of its budget | 36 | 14 |
| the stretch turns into something not regular, or too many patterns | 29 | 0 |
| proved | **0** | **0** |

A machine with a stretch at both ends can count in two rows. Each window width had 1 second and 300,000 windows; the
last width that fails decides nothing by itself, so `per_window` in the tables lists all of them. `outcome` is one
label for the whole row, taken in the order: new pattern, loss, budget, halt.

What is missing is the same as in the Lean proof: a limit on longer blocks near the stretch, which windows of a fixed
number of cells cannot express. The proved machine itself runs out of budget here. A better version would use windows
made of blocks with their exact lengths.

## Files

- `results.tsv`: all 908 ends of the 454 undecided machines
- `controls.tsv`: the 100 machines of the list known never to halt
- `tail_search.cpp`: the program (trusted C++)

```
g++ -O3 -march=native -std=c++17 -o tail_search tail_search.cpp
./tail_search 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB R 20000000 1
```
