# 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF

bbchallenge id 17826. One of the six-state holdouts whose halting from blank tape is open (group G11, family **two-ended counter, (10)^n left / 110 digits right**). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 1RC | 0RB |
| C | 1LA | 0RD |
| D | 1LA | 0RE |
| E | 1RF | --- |
| F | 0LC | 0LF |

## Status

Open. The whole run is decoded (25 December 2026): rounds of a binary counter with one travelling defect, the same counter
as in `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` with other rules for the defect. Lean (kernel): the machine never halts if
the defect of every round from 13 on is gone when its round ends (`lean/Defect.lean`). 200,000 rounds, more than
10^91,869 steps, without a halt.

## The run as rounds with one defect (25 December 2026)

Read the tape right of the head in the words `L = 1010`, `O = 000`, `I = 100`. A *visit* A(S) starts in state C on the
first cell of `S`, with `1 0` behind the head, and ends in state A just behind these two cells. It adds 1 to a binary counter in which `O` and `I` are
the digits, lowest first, and every carry that crosses an `L` is doubled:

    A(L W) = L A(A(W))     A(O W) = I W           A(I W) = O A(W)          A(blank) = I

A *round* turns `S` into `1 0 A(S)`. The new `10` does not fit the words. It is a defect, `x = 10`, and it can turn into a
single `1`; the counter pushes it away from the head:

    A(x O W) = O x W       A(x I W) = L A(1 W)    A(x L W) = L A(A(x W))
    A(1 O W) = O 1 W       A(1 L W) = x O W       A(1 I L W) = O I A(A(x W))
    A(1 I I W) = O I A(1 W)                       A(1 I O W) = O L A(A(W))   (the defect is gone)

In front of blank tape `x` and `1` are `I`, and `x I` is `L`. DeepMind's file proves the counter rules; what it leaves
out is the word `11`, which is where the defect turns.

**Lean (kernel), `lean/Defect.lean`.**

- `sound`: every rule is a run of this machine's own table.
- `total`: from a tape with at most one defect any number of visits return and leave at most one defect. The machine
  cannot halt there. It needs two defects.
- `round13`: round 13 starts at step 133,679, with one defect in front of a tape without any. (Round 12 has two.)
- `nonhalt_of_clean`: if every round from 13 on ends without a defect, the machine never halts.
- `nonhalt_of_need`: it is enough that `nx W <= 1` for the tape `x W` of every round. `nx W` is a short recursion over
  the words that bounds how many visits the defect needs.

**The run.** `c/toksim.cpp` of `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF`, compiled with `-DTHIRD`, runs these rules on whole carries. Its tape is the same as that of
`py/defect.py` after rounds 60 and 300, which in turn agrees with the shared odometer map in every round from 13 to 300.
In 200,000 rounds no two defects met. From round 22 on every defect died at `1 I O`, inside the tape (in rounds 16,
19, 20 and 21 it got to the blank end). The largest carry of the last round has 305,186 bits, so the run is
longer than 10^91,869 steps. From round 100 on the defect gets into the digits at the far end in 31% of the rounds and
eats 2.16 of them per round on average, at most 53; a round adds 4.

**The margin.** The round tape is `L^m x U`, and the defect gets 2^m visits. In rounds 13 to 700 it needs 6 in most
rounds and never more than it gets. From round 50 on m = k - 10 in every round k looked at (every 50th up to 500).

**Open.** Whether every defect dies in its round. This is a question about the digits of a doubling counter, as for
`1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` and `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---`. A proof for one would probably carry over, since only the rules for the defect differ.

    python3 py/defect.py random 3000      # every rule against the machine, on random tapes with one defect
    python3 py/defect.py rounds 300       # the rounds against tools/outside/counters
    python3 py/defect.py need 700
    g++ -O2 -DTHIRD -o toksim ../1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/c/toksim.cpp && ./toksim 30000 10000   # 28 s

## Earlier view: events at cell 22

An **event** is the head in state A on cell 22 (cells from the start cell). Left of it: a binary counter, 4-cell
digits `1100` = 0, `1110` = 1, lowest digit next to a fixed `1110`; each event adds 1 (22n steps more for n carried
ones). Then the head crosses the fixed word `1100 1010 (1001010)^a` (a = 5 at step 10^9) to a nested counter of
3-cell digits (`000`, `001`, `010`, separated by single 1s and runs of `1001010`) and changes it: one digit after a
plain increment (40a+86 steps), more after a long carry. Example, events 1,490,258-1,490,287 (steps
1,000,000,220-1,000,012,872): event lengths 286, 794, 286, 320, 286, 960, ... (long after long carries). The left end
is visited when the left counter overflows (left end at cell -68 at step 3·10^9); late in the run (2.9·10^9) events
alternate with a 6-step event `A> 0 1 0 0 0` -> `A> 1 1 0 1 0`.

**Proved** (`lean/Events.lean`): 31 rules mined from the run (`py/mined.txt`; `py/hand.py` is empty), each for every
value of its repeat counts, among them the plain increment with any carry over the fixed word of any length.

**Coverage** (3·10^9 steps): 13,812,757 events, 6,176,693 matched (44.7%).

**Where it can halt.** From `D> 1 1` it halts (Lean `halt_ctx`); every halt passes through it (from the table: D1 = 0RE, E1 halts). In 3·10^9 steps this never happens (`evcov ... D:11`:
0 hits): the tape words put a 0 after every 1 that D reads. The CTL search (`bbtools.ctl` at K = 3, 4, 5) leaves
halting contexts `E> 1` with left `001`/`0010`/`00101` that it cannot exclude.

## Files

- `lean/Defect.lean`, `py/defect.py`: the rounds with one defect.
- `py/events.py` writes `lean/Events.lean` and `c/rules.txt`; `py/mined.txt`, `py/hand.py`.
- Batch tools in `../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/` (`c/evcov.c`, `py/miner.py`, `py/autoev.py`, `c/ev.c`):
  `./evcov M 3000000000 22 A c/rules.txt 0 0 D:11`.
- `lean/rules.py` writes `lean/Rules.lean`.

## Next steps

Show that a defect always dies in its round, for this machine or for `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF`. The event rules above are no longer needed for that.

## Pages

- [`pages/holdouts/1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF/explainer.html`](../../pages/holdouts/1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF/explainer.html)
- [`pages/holdouts/1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF/proof-status.html`](../../pages/holdouts/1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF 20000000000
gcc -O2 -o ctxcount holdouts/1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c/ctxcount.c && ./ctxcount 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF 1e9 D 2
```
