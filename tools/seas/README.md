# Sea signatures and round logs

Small tools for reading a holdout's tape as a periodic background ("sea") with defects, written for the F11 decode
queue (`holdouts/F11_SEAS.md`).

| file | what it does |
|---|---|
| `turns.c` | the tape each time the head extends it on one side (`R`, `L`, or `B` for both, alternating) |
| `seasig.py` | the sea signature: the dominant periodic words (least rotation, period up to 24) at the last right and left turn, and the irregular share |
| `turnsat.c` | the tape at given step counts and at the first right and left turn after each |
| `defects.py` | the defect count of each snapshot: how many pieces the sea is cut into, sea share, widest defect, growth exponent |
| `defect_table.py` | sorts machines into the four classes of `holdouts/F11_SEAS.md` part 3 and writes `holdouts/f11_defects.json` |
| `rounds.c` | one line per return of the head to the left end: step, steps in the round, left end, furthest cell reached, right end (finds phases of equal rounds) |
| `snapat.c` | the whole tape at given steps |
| `comp.py` | writes a tape as runs of periodic words, `(11010011)^864 1111…` |

```sh
gcc -O2 -o tools/seas/turns tools/seas/turns.c
python3 tools/seas/seasig.py 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE--- 1e9
gcc -O2 -o tools/seas/rounds tools/seas/rounds.c && tools/seas/rounds 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE--- 1000000000 | awk 'NR%200==0'
gcc -O2 -o tools/seas/snapat tools/seas/snapat.c && tools/seas/snapat 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE--- 300085859 300191346 | python3 tools/seas/comp.py
```
