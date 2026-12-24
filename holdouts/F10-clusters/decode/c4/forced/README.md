# Free trip counts: a drift statement for C4

Programs behind the section "A drift statement" of `../../README.md`, for `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`.
All of it is trusted computation or random search; nothing here is a proof. Output: `results.txt`.

`forced.h` is the pair model of `../qsim2.cpp` with the number of trips of each visit chosen by the caller. A sequence
T goes in, the sequence F(T) of payoffs (n1+1)/2 of the front blocks comes out; the real machine is T = F(T).

| program | what it does | command used |
|---|---|---|
| `selfcheck.cpp`, `selfcheck_seed.py` | feeding back its own payoffs reproduces the real run | `python3 selfcheck_seed.py > seed.txt; ./qsim2 20000 2 > log.txt; ./selfcheck seed.txt log.txt 19000` |
| `shift_law.cpp` | F(T+3)[i+1] = F(T)[i] + 3 | `./shift_law` |
| `free_level.cpp` | random T at or above m: lowest payoff, lowest average over k blocks | `./free_level` |
| `drawdown.cpp` | hill climbing with window sums as the measure | `./drawdown 31 3 20 1 150` |
| `periodic.cpp` | all periodic T of small period: mean out against mean in | `./periodic 30 2 14 14` |
| `generations.cpp` | hill climbing for the lowest payoff K generations after T >= m | `./generations 26 3 8 50 23 60` |
| `worst_queue.cpp` | hill climbing over clean starting queues of the real machine | `./worst_queue 60 8 25 5` |
| `window_closure.cpp` | is a rule on L neighbouring payoffs closed under F? | `./window_closure 26 10 3 540 7` |

Build: `g++ -O2 -o NAME NAME.cpp`. The climbs stop on a time limit, so their run counts vary.
