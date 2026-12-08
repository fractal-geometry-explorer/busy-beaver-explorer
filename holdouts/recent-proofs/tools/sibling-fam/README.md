# Does a run enter another start's closed family?

Tools for `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` (8 December 2026): its run is the mirror image of the run of
`1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---`'s table from blank tape in state B, and that run enters the closed family
`Fam` of the other machine's Lean proof (`lean/OneRun.lean` there).

```sh
gcc -O2 -o simall simall.c && gcc -O2 -o runto runto.c
# every moment the head is on the blank cell at the left end in state C with 0 1 0 under and after it (a sweep start)
./simall 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- B 78000000 > sib.txt      # 4,005 lines, 24 MB, 10 s
python3 fam2.py sib.txt first     # first member of Fam: 77699191 ('N', 2, 3912, ((2, 6),), 9)
./simall 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- A 2000000 > anc.txt
python3 fam2.py anc.txt | head -1  # control: the other machine's own entry, 58429 ('N', 2, 72, ...)
./runto 1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA--- 77699191   # the holdout's own table: state B at the right end, tape read leftwards
python3 comp.py < sib.txt | less  # the run in words: W = 110, V = 100, Wn / Vn = n copies
```

`fam2.py` tests the three shapes of `Fam`: `cfg p (lv 0 y T)` (N), `cfgOne p X T` and `Cp n w (encs ((a, b) :: Ls)
(tl i))`, with every side condition of the Lean definition (`DeepT`, `BigL`, the 32 tape ends of
`data/tails.json`, the bounds on p, y, X, a, b, n, w). It parses the levels in all ways (the split of a tape into
levels and a tape end is not unique) and reports the first parse that satisfies them.
