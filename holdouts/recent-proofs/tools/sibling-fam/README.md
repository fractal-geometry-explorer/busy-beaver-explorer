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

## Kernel-only version (`gen.py`, `plan.py`, `dump.c`)

```sh
gcc -O2 -o dump dump.c
./simall 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- B 77699192 > sib.txt
python3 plan.py            # clean phases (sweep lemma) vs kernel segments: 19 phases, 59,347,692 steps by `phase`,
                           # 18,351,499 steps in 20 kernel segments; writes seg.json
python3 gen.py OUTDIR 250000 40000   # SibK000..SibK089.lean (files of at most 250,000 steps, kernel pieces of
                                     # at most 40,000) and SibKernel.lean
```

A 40,000-step piece takes about 16 s and 2.5 GB of kernel time and memory (memory grows with the steps of one
evaluation: 250,000 steps in one piece ran out of 15 GB). The files were checked as four long-run jobs
(`1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA----kernel-c1` to `-c4`).

## Other screens of 8 December 2026

- `otherstart.py N`: for every open holdout and each of the five other start states, do the two runs of the one table
  share a configuration within N steps (`tools/c/cfgmatch.c`)? Result at N = 10^6 below and in the note.
- `wphase.py MACHINE LOG10`: the phase table of a clock-and-word machine (block, word length, ticks per phase), with
  `clock.py` of `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`.
