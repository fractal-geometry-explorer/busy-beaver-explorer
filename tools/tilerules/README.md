# Recursive rules on half a tape

`tilerules.cpp` reads a machine's table and looks for a rule of this kind. Cut one side of the tape into short words ("tiles") from a small set. The head enters the first tile in some state, may go on into
the next tile a few times, and always comes back in the same state. Then every way in is a *move* with a rule such as

    D (0 rest) = 1 (E rest)        E (1 rest) = 0 (D (E rest))

and what happens to the tiles near the head never depends on the tiles behind them. The rule follows from the table alone and holds for any number of tiles. How much of the tape is made of such tiles is measured, not proved, and
a rule does not say that the machine's run uses every move in it.

It started with `1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB`, whose counter had been called chaotic: a visit there is exactly one such move (proved in Lean, see its folder).

## Result for the 447 open machines (27 December 2026)

150 machines have a rule on a stretch that makes up at least a quarter of the tape after 2·10^7 steps (`results.txt`). `mixing.py` then asks how many different actions long random rows of moves send on, for rows of 32 and 128 moves:

| different actions, 128 moves | machines | meaning |
|---|---|---|
| fewer than 8 | 135 | regular: rows of moves can probably be done many at a time |
| 8 to 22 | 8 | seven of them are the machines with a clock at one end, all with the rule `a(0 r) = 0 b(r)`, `a(1 r) = 1 a(a(r))`, `b(0 r) = 1 a(r)`, `b(1 r) = 0 r` |
| 46 and more | 7 | the rule mixes: no way to skip ahead is known |

The numbers are measurements on random rows and give an order in which to look, no more. The seven that mix are the first lines of `results.txt`. Every rule there has one return state; rules where the return state
depends on the move are not searched for.

## Run

```sh
g++ -O2 -o tilerules tools/tilerules/tilerules.cpp
./tilerules 20000000 < machines.txt | sort | python3 tools/tilerules/mixing.py > results.txt      # 45 s and 1 minute for 447 machines
```

Columns of `results.txt`: actions for 32 moves, actions for 128 moves, share of the tape, machine, rules. `D01>11E` means: the head comes in state D onto tile `01` (written from the head outwards), leaves `11` and sends on E.
