# Can the end of the word stop the front program? (27 December 2026)

For the 11 two-word sweepers of `tools/py/bbtools/tokens.py`. All of them are open, and stay open. Everything here is computed,
not proved in Lean. The idea is from cryptids PR 123: study a whole class of words instead of the words of the run.

**Weights.** Behind the beginning of the word that no longer changes, start with the number of visits the front has there. Double it at
a separator, divide it by 3 at a digit. This weight is about the number of visits that reach a place in front mode (6 times
the old weight in modes Z, O and T, 36 times when back in step, which is again the weight in the new word). In rule a the front also sends as many
visits ahead of itself as it has.

**The check.** Cut the word where the weight falls below `3 L0` and where it rises to it again. The visits can only run out in such a
low piece. `tail.cpp` starts from the low pieces of rounds 40 to 44 and applies every round that could reach them: every mode, and every
number of visits within `eps` x weight + `c`. The digits farther up are left free. Runs of one digit longer than `R` are kept as "any length".
It ends with a closed set of pieces, or with a piece on which the program stops.

| machine | rule | result |
|---|---|---|
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` | e | stops after 7 rounds in a row at the end of the word, counts within 1% + 1 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` | c2 | no stop, 34,418 pieces, counts within 6% + 1 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---` | g | no stop, 145,705 pieces, counts within 3% + 1 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---` | f | stops after 10 rounds in a row at the end of the word, counts within 1% + 1 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---` | d1 | no stop, 364,651 pieces, counts within 6% + 1 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` | d2 | no stop, 412,020 pieces, counts within 6% + 1 |
| `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---` | a | stops after 4 rounds in a row at the end of the word, counts within 1% + 1 |
| `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` | b | no stop, 34,418 pieces, counts within 6% + 1 |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---` | c1 | no stop, 32,625 pieces, counts within 6% + 1 |
| `1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA` | c1 | no stop, 32,625 pieces, counts within 6% + 1 |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | a | stops after 4 rounds in a row at the end of the word, counts within 1% + 1 |

**No stop** means: if the machine halts, then in some round after round 40 the number of visits at a place of weight 39 or more differs from
its weight by more than the percentage + 1. One front that gets all the way to the end of the word is not enough.

**A stop** is not a halt of the machine. The word that stops belongs to the class; the run is not known to make it. For these four
machines, rounding alone is no obstacle, so a proof needs to know more about the digits. The stops found take several rounds in a row whose
front gets to the same low place, 4 for rule a, 7 for rule e and 10 for rule f (`2S22S22S1S102` is the last piece there). Smaller errors and a higher
cut (a: 120 and 0.3%, e and f: 60 and 0.5%, run before the starting weight of these rules was corrected) also found stops.

**Measured.** In rounds 41 to 300 the counts at places of weight 39 or more were within 0.0001% + 1 of the weights, for all 11.

**Open for the seven.** Rounding errors can add up only along a stretch whose weight stays near one low level for many tokens. The way we
see for that to arise is that front after front gets down to that level. No argument is known that excludes it.

**Checks of the program.** `test_tail.py` compares it with `bbtools.tokens` on 200,000 random visits per machine, stops included, and on 100,000 random
words with runs of any length for every rule but a.

    g++ -O2 -o tail tail.cpp && python3 test_tail.py     # under a minute
    python3 test_tail.py all                             # the table, about 2 minutes
    python3 test_tail.py counts MACHINE 300
