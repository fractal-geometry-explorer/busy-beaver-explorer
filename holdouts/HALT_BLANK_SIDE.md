# Holdouts that can halt only at one end of their tape

Written by `tools/haltside/blankside.py`. For 28 of the 448 open holdouts, a halt from blank tape can happen only
when at most `n` cells lie between the head and the blank tape on a named side. For 23 of them `n` is 0: **all cells on that
side of the head are 0**. Lean proves it for each of the 28 (`BlankSide.all_halt_near_end`, `tools/haltside/lean`, by compiled
evaluation).

So such a machine cannot halt in the middle of its tape. Between two visits to the named end nothing has to be checked, and a
search for a halt only has to follow those visits. The statement gives no estimate of the odds.

The 74 open holdouts of [HALT_SIDE.md](HALT_SIDE.md) can only halt on *untouched* tape, which is stronger; they are not
repeated here. The other open holdouts are not settled by this method: it finds a possible halt further inside the tape, which
may or may not really occur.

**Method.** Each half tape is replaced by a short summary, for example its last few runs of equal cells, with the length of a run
kept only up to a cap and a remainder. For most machines the point is a parity: for example, every run of 1s between two 0s has odd
length. From blank tape, the program collects all situations that can follow one another (state, cell under the head, the two
summaries). If every halt among them is at an end of the tape, so is every real halt.

- **side**: the side of the head on which the tape ends at a halt; **n**: at most this many cells of it are not beyond the end
- **summary**: what is kept of a half tape. "2 runs, 1s 2/2, 0s 2/1" is the last 2 runs, with cap 2 and step 2 for runs of 1s
  (this keeps the parity) and cap 2 and step 1 for runs of 0s
- **states**, **situations**: sizes of the automata that read the left and the right half tape, and of the closed set
- **odds**: the outlook recorded in the machine's `status.json`

| machine | side | n | summary | states | situations | odds |
|---|---|---|---|---|---|---|
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | left | 0 | 3 runs, 1s 3/2, 0s 3/1 | 17, 26 | 1,112 | probably-halts-unreachable |
| `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` | right | 0 | last 4 cells, length mod 4, ones mod 2 | 27, 35 | 1,249 | negligible |
| `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` | left | 0 | 2 runs, 1s 2/2, 0s 2/1 | 8, 12 | 321 | probably-halts-unreachable |
| `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | right | 0 | 2 runs, 1s 2/2, 0s 2/1 | 9, 8 | 188 | negligible |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | right | 0 | 3 runs, 1s 3/2, 0s 3/1 | 22, 23 | 1,103 | negligible |
| `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` | left | 0 | 2 runs, 1s 2/2, 0s 2/1 | 8, 8 | 189 | probably-halts-unreachable |
| `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` | left | 0 | 2 runs, 1s 2/2, 0s 2/1 | 8, 11 | 193 | probably-halts-unreachable |
| `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA` | left | 0 | 2 runs, 1s 2/2, 0s 2/1 | 8, 9 | 184 | probably-halts-unreachable |
| `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA` | left | 0 | 2 runs, 1s 2/2, 0s 2/1 | 8, 9 | 205 | unknown |
| `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` | right | 0 | 2 runs, 1s 3/2, 0s 3/1 | 23, 11 | 942 | negligible |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | right | 0 | last 4 cells, length mod 4, ones mod 2 | 27, 35 | 1,249 | negligible |
| `1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB` | left | 0 | 2 runs, 1s 3/3, 0s 1/1 | 10, 11 | 409 | probably-halts-unreachable |
| `1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB` | left | 0 | 2 runs, 1s 2/2, 0s 2/1 | 8, 9 | 184 | unknown |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | right | 0 | 2 runs, 1s 3/2, 0s 3/1 | 5, 15 | 198 | coin-unreachable |
| `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` | right | 0 | 2 runs, 1s 3/2, 0s 3/1 | 23, 11 | 946 | negligible |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | left | 0 | 4 runs, 1s 3/2, 0s 3/1 | 35, 19 | 684 | negligible |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | right | 0 | 5 runs, 1s 5/2, 0s 2/2 | 11, 234 | 1,941 | probably-halts-unreachable |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC` | right | 0 | 3 runs, 1s 3/2, 0s 3/1 | 68, 25 | 2,983 | probably-halts-unreachable |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE` | right | 0 | 3 runs, 1s 3/2, 0s 3/1 | 68, 25 | 3,113 | probably-halts-unreachable |
| `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB` | right | 0 | 2 runs, 1s 2/2, 0s 2/1 | 11, 8 | 193 | probably-halts-unreachable |
| `1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB` | left | 0 | 2 runs, 1s 2/2, 0s 2/1 | 8, 12 | 413 | probably-halts-unreachable |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | left | 0 | last 4 cells, length mod 4, ones mod 2 | 35, 27 | 1,246 | negligible |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | right | 0 | 2 runs, 1s 3/2, 0s 3/1 | 9, 13 | 168 | probably-halts-reachable |
| `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` | left | 1 | 2 runs, 1s 2/2, 0s 2/1 | 9, 11 | 216 | probably-halts-reachable |
| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` | left | 1 | last 4 cells | 16, 19 | 933 | probably-halts-reachable |
| `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` | right | 1 | 2 runs, 1s 2/2, 0s 2/1 | 13, 9 | 303 | unknown |
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | left | 3 | 2 runs, 1s 3/2, 0s 3/1 | 19, 13 | 825 | unlikely |
| `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF` | left | 5 | 2 runs, 1s 3/2, 0s 3/1 | 28, 42 | 2,693 | probably-halts-unreachable |
