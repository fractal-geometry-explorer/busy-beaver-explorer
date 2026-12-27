# One side blank, the other side anything

Question: the head starts in state A on a blank cell, one side of the tape is blank, and the other side may hold anything. Is there a tape for which the machine halts?

If there is, then no argument that starts at the blank tape and looks at one side only can prove that the machine never halts: it has to know something about the other side too. (An argument that starts later, from a tape
the run has already built, is not ruled out.) If no such tape exists, the machine never halts, because the blank tape is one of them.

`oneside.cpp` follows all free tapes at once. When the head meets a cell of the free side for the first time, only its state and the word on the known side matter, so equal cases are merged. Then it tries long random tapes. `guided.cpp` is a guided search for the sides that are left. `check.py` runs
every halting tape again with a separate plain simulator.

## Result for the 608 holdouts (27 December 2026)

- **1,204 of the 1,216 sides have a halting tape** (`halting_tapes.txt`, all confirmed by `check.py`). For 1,154 of them at most 17 cells of the free side are read. Half need at most 4, the longest needs 840.
- **12 sides, of 12 different machines, have none so far.** `oneside.cpp` followed every free tape for 17 to 28 cells, or up to 1.5 million different cases, and then ran long random tapes, which left 19 sides. The guided search
  found a halting tape for 7 of those, with 29 to 237 free cells. This is a measurement, not a proof: two of the seven tapes came up only in a second or fourth run, so more runs may find more.
- Of the 12 machines, 4 are known never to halt and 8 are open. That is no sign that the other 8 never halt.

| machine | blank side | status |
|---|---|---|
| `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD` | right | open |
| `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` | right | open |
| `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` | right | open |
| `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---` | left | open |
| `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` | left | open |
| `1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD` | right | open |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | left | open |
| `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` | right | open |
| `1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB` | left | never halts (busycoq PR 132) |
| `1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF` | left | never halts (busycoq PR 133) |
| `1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF` | left | never halts (busycoq PR 135) |
| `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF` | left | never halts (busycoq PR 134) |

**Looking for a proof.** For each of the 19 sides left by `oneside.cpp` we grouped the words on the known side by the cells that can follow (1 to 10 cells) and by the last 0 to 3 gaps between walls, and read the groups as an automaton (as in
`holdouts/1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/c/rightlist.cpp`). None of the 13 settings closed: small groups let in a false halt, larger ones still leaked at the cut-off. For `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` two settings looked closed for words
of up to 24 cells, and leaked for words of up to 30.

## The guided search

On these sides the words that the search reaches are about one changed cell away from a word that halts, all of them, so the distance to a halt gives no direction. `guided.cpp` learns a direction instead: it changes 1 to 3 cells of words it has reached, keeps those that
lead to a halt as examples, and trains a small classifier to tell them from the words it reaches. A beam search then follows the words that look most dangerous. On `1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LA---_0RA0RF` (left side blank) it finds
a tape with 42 free cells in 15 seconds (`guided ... L 15000 150 1 0.4 5 10`), and a first version of the program found one with 26. Random tapes gave 571.

## Use

```sh
g++ -O2 -o /tmp/oneside tools/oneside/oneside.cpp
/tmp/oneside MACHINES.txt 60000 0 0 4 < /dev/null        # part 0 of 4, all free tapes at once, no random tapes; under 2 minutes for 608 machines
echo "MACHINE R" | /tmp/oneside MACHINES.txt 1500000 12 0 1   # one side, deeper, then 12 s of random tapes
g++ -O3 -std=c++17 -pthread -o /tmp/guided tools/oneside/guided.cpp
/tmp/guided MACHINE R 25000 90 77 0.5 10 9                     # guided search on one side, about 1 minute; try several seeds (77)
python3 tools/oneside/check.py                                 # check all tapes again (about 5 minutes)
```

The files list tapes outward from the head. `R` means that the right side is blank and the left side is free. Always run `check.py` on new tapes: it caught three false halts from a leftover-cell bug in an early version.
