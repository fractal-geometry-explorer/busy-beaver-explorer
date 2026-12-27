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

## The front of the tape (27 December 2026)

A round tape is `L^m x U` with `x` the defect. The front of `U` settles for good and only a short stretch near the digit
end still changes. This section says why, and how much margin the defect has.

**Digits travel through doublers.** The defect takes two visits to cross `I L` and leaves `L I`: a single digit `I` moves
one word away from the head. A word made of `L` and `I L` (a *lane*) is therefore crossed always, whatever stands behind
it, and a round turns the tape `L^m x w ...` (`w` a lane, followed by `L` or `I`) into `L^(m+1) x w ...`: all digits of the
lane move one word and one new `L` appears in front. That is why the front looks frozen when it is read from the defect on.

**Lean (kernel), `lean/Lane.lean`.**

- `cross`, `lane_step`: the two statements above, for every lane and every tape behind it, given enough visits.
- `lead`: as long as every defect died in its round, the tape of round k starts with at least (k + 7) / 2 words `L`, so the
  defect of round k gets at least 2^((k + 7) / 2) visits. (Measured: m grows by exactly 1 in every round from 45 to 700.)
- `nonhalt_of_need_lead`: the machine never halts if in every round k from 13 on `nx r <= 2^((k + 7) / 2)`, r being the
  tape behind those words. The condition of `nonhalt_of_need` with the supply of visits made explicit.
- `lc_mono`: from round to round the number of `L`s among the first j words never drops, for every j. So the height of a
  position (doublers minus digits in front of it) never falls; it rises by 0, 2 or 4 per round, 4 where the defect is dead.

**What still changes** (`py/front.py 700`): from the end of the lane to the last `L` there are 90 words in the median and 184
at most (rounds 100 to 700), and this does not grow with k, while the tape itself has about 4k words.

**The margin, against any tape** (`c/margin.cpp`, a search). The defect can outlive its round only if it gets down to height
about 0. The digits below a certain height are always the regular far end `I O O O I O O O ...`, in which a defect dies after a few
words. Call the lowest height in front of that regular part the floor. The program puts an arbitrary word P in front of the
regular far end, gives the defect unlimited visits and follows the floor. It gives the same words as `py/defect.py` in four
comparisons (up to 110 rounds). Largest fall of the floor found:

| P | after 10 rounds | 20 | 30 | 40 | 60 | 120 |
|---|---|---|---|---|---|---|
| none | 28 | 10 | 1 | -18 | -44 | -103 |
| all words of length 6 | 31 | 25 | 11 | -1 | -24 | -95 |
| hill climbing, length 15 | 32 | 26 | 19 | 2 | -24 | -100 |
| hill climbing, length 40 | 27 | 18 | 7 | -8 | -36 | -102 |

So the worst tapes found cost about 30 heights for some 10 rounds; after 60 rounds the floor was higher than at the start in
every case. In the real run the floor would have to fall from about k to 0.

The same with periodic words up to 150 words long (`repeat`): never above 28 after 10 rounds, -40 after 60.

**Why this is not a proof, and what would make it one.** The table is a search over short, periodic or hill-climbed P, not
over all P. If the statement "after 60 rounds the floor is not lower" held for every P, the machine would never halt. Two
parts of it can be looked at alone:

1. *Every tape gains.* For a position j inside P, not yet in the block of `L`s in front, h_N(j) >= min(h_0(i), i <= j) + N - 13 for
   N = 60 and 80 in all hill climbing on words of 100 to 250 letters. So the floor over the old part of the tape seems to rise by about 1 per
   round, whatever P is. `lc_mono` proves only that it does not fall. The obvious case is a run of `O` behind an `L`: the first pass turns
   its first `O` into `I`, the second turns that `I` into `L` and lifts everything behind it by 2.
   A finite check of this (a bounded credit for each position, read off the last one or two digit runs before it) did not close,
   not even for a gain of 1/8 per round. A lowest position can stand still while the defect crosses it as `x` in k rounds running. Shortest
   words found: 9 for k = 3, 15 for 4, 20 for 5, 26 for 6, 34 for 7, 44 for 8 (`OLLOIOLLILIOOIILLIOOOLOIOOILIIIOLIOLOOOIIILO`).
   Such a check has to look back that far, and if k has no limit none closes. Charging each
   digit run instead does not work either: from `(ILLO)^n` one round makes about n more runs and lifts the end of the word by 0
   (checked for n = 10, 20, 40), and a single run of 8 digits already loses 6 (`IIIOOOOO` before 30 `L`s).
   What may be easier: at the end of the lane the height is at least m, the number of `L`s in front, so the floor is at least m
   minus the unsettled stretch. It is enough that this stretch stays shorter than m by a margin (at most 184 against m = k - 10 up to round 900).
   Not proved, and it needs more than the rules above: if the defect may leave the lane with any number of visits used up, a search gets a stretch
   longer than m (about 460 against 293 after 300 rounds). The floor still rises against that opponent. An equivalent form in one number:
   words not yet reached rise by exactly 4 per round, so it is enough that the irregular part of the tape ends before word 4k - c in
   every round k (measured: about 3k + 17). A free opponent at the far end got at most 47 words ahead of 4k, near round 24, and then fell back (beam search).
   *This cannot be proved while forgetting the exact debt* (visits used up). Let the debt after each `L` be either 2 or 4, as an opponent likes:
   then there is a tape with the regular far end that every round moves 8 words to the right, so the far end is eaten at 8 words per round for ever
   (`./multi 1 8 57 4`). A window of the last K words with free entry also loses 8 per round, for K = 4, 6 and 8 to 12.
   *With the exact debt* `c/multi.cpp` looks for tapes that one, two or three rounds turn into themselves moved right by V words. The search is exhaustive for
   the debts named:

   | rounds | V | debt up to | result |
   |---|---|---|---|
   | 1 | 4 | 57 | found: `...LILOILIO LILOLOIIOOOOO IOOO IOOO ...`, 4 words per round |
   | 1 | 8, 12 | 200 | none |
   | 2 | 12 (90), 16 and 20 (57), 24 and 28 (40) | in brackets | none |
   | 3 | 16 (24), 20 and 24 (16) | in brackets | none |

   So 4 words per round can be kept up, and then the height at the far end stays where it is: an opponent who picks state and debt (below 16) in front of
   97 words of the first pattern held it for all 200 rounds tried. Nothing that repeats within three rounds is faster. Longer or non-repeating ones are not excluded.
2. *New low positions are laid only in short bursts.* A hit on the regular part ends at most a few words inside it. An
   opponent who picks how the defect arrives there in every round got 8 such hits in a row and then fell behind (beam search).
   Without part 1 this opponent is too strong: he can hold a low position in place by sending the defect through as `x` every time.

    python3 py/front.py 700                                   # 9 s
    g++ -O2 -o margin c/margin.cpp -lgmpxx -lgmp && ./margin all 6 && ./margin climb 15 40 1 4 && ./margin repeat 2 20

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
- `lean/Lane.lean`, `py/front.py`, `c/margin.cpp`, `c/multi.cpp`: the front of the tape and the margin.
- `py/events.py` writes `lean/Events.lean` and `c/rules.txt`; `py/mined.txt`, `py/hand.py`.
- Batch tools in `../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/` (`c/evcov.c`, `py/miner.py`, `py/autoev.py`, `c/ev.c`):
  `./evcov M 3000000000 22 A c/rules.txt 0 0 D:11`.
- `lean/rules.py` writes `lean/Rules.lean`.

## Next steps

Show that a defect always dies in its round, for this machine or for `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF`. The event rules above are no longer needed for that.
For this machine it would be enough to show that the floor of `c/margin.cpp` is never lower after 60 rounds, for every word P
in front of the regular far end. The first part to try is that every tape gains ("The front of the tape", part 1).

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

## 500,000 rounds in Lean (27 December 2026)

The computed run of 200,000 rounds rests on a C++ engine. Lean now runs rounds itself, further, with a program that it has
proved right. The program has two parts.

**The end of the tape** (`lean/Program17826.lean`). This is the program of `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` with this
machine's rules for the defect: one pass over the tape with the number n of visits carried along. k doublers turn n into n 2^k, a
block of l digits with value v turns it into (v + n) / 2^l (rounded down), and the defect `x` or `1` has a rule for each word it can
meet. The program stops with nothing where a defect gets no visit, except next to blank tape, where the defect is a plain word.

**The settled front** (`lean/LaneRounds.lean`). A round does not read it. The front is `L^m u` with `u` a lane (words `L` and `I L`),
and a round turns it into `L^(m+1) u` and takes the next `L` for that. What comes out of the lane is all the rest of the tape needs, and
that is 2^A - C visits: `L` doubles A's power and C, `I L` adds 2 to C (`num_eq`, `cross`). From one round to the next C stays and
A grows by 1. So a round costs only the stretch behind the lane, never more than 215 blocks in the first 100,000 rounds while the
whole tape had 95,000. Lane words at the start of that stretch join the lane after each round; if the stretch starts with `O`,
the lane gives words back first.

- Kernel: what the program returns is the tape after the round, and the round takes at least as many steps as the largest number
  of visits seen (`run_sound`, `step_sound`, `far_sound`; `still_running` in `lean/FarLink.lean` for this machine's own table).
- Compiled code (`native_decide`, `lean/check_big.sh`, about 17 minutes): 500,000 rounds from round 13 on, so **the machine is
  still running after 10^229000 steps** (`runs_far` in `lean/Far.lean`).

This does not touch the open question, whether every later defect dies in its round too.
