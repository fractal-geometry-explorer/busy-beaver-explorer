# nestwin: a window that grows around the busiest cell

`nestwin.cpp` runs a two-symbol machine exactly, far past plain simulation, when the tape around one busy spot holds
counters on one or both sides. The window starts as the busiest cell and grows by one cell at a time. For each content
of the window, entry side and state, the table keeps how the head leaves it, the new content and the number of steps.
An entry for n + 1 cells is built from entries for n cells, so 2^k trips of a binary counter cost a few entries per
bit.

**The order in which cells join decides the speed.** A cell that is visited more often has to join earlier. Otherwise the window holds
the low digits of one counter without those of its partner, and the number of contents doubles with every digit.
So visits are counted in a plain sample, and counted again at each larger scale, with the window moving in one piece
and the cells outside it simulated one by one. When one move needs too many new entries (`--budget`), the pattern
has changed, and a new centre is chosen. A fixed order was tried in `../chain2/spiral.cpp`, without a speed-up on its machine.

**Exactness.** Every entry is a real run of the machine, so the order and the settings change the speed only.

## Checks (25 December 2026)

On `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` and `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---`:

* `--check 500`: the tape, head and state equal plain steps at 500 random stops, up to 1.19·10^10 and 1.01·10^10 steps.
* `--compare states/MACHINE.txt`: at the steps where a run of the separate engine `../chain2/chain2x.cpp` was saved
  (2.2·10^178 and 1.5·10^174), the tape is the same cell by cell, and so are the head and the state. This takes about 35 seconds each.
* The same comparison between two runs of this program with another first sample, so with other windows, at 10^340 and 10^349 steps.

## Depth

| machine | before (chain2x) | nestwin, 7 minutes, one core |
|---|---|---|
| `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` | 1.93·10^160 | 10^924, no halt |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | 6.23·10^149 | 10^899, no halt |

A deeper run does not show that a machine never halts.

## Use

    g++ -O2 -std=c++17 -DNW=64 -o nestwin nestwin.cpp -lpthread
    ./nestwin MACHINE --seconds 60 [--ck FILE] [-v]
    ./nestwin MACHINE --check 500
    ./nestwin MACHINE --compare FILE

`--ck` writes chain2x's state format, so either engine's states can be compared. The defaults (`--budget 30000 --vis 3000
--ent 16`) suit these two machines. Larger samples were much slower on both. The step count is limited to 64·NW bits.
