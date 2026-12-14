# Gear screen and complement-skeleton screen (13 December 2026)

Two screens over the 608 list, suggested by the maintainer's proofs of 13 December (busycoq BB6 `38e75fb`
`SOC_Long49b.v` and `1db1e73` `Eqv_Long45.v`). Results and discussion:
[`../../gear-screen-dec13.md`](../../gear-screen-dec13.md).

## 1. Gear screen (`gear.c`)

For a machine, both orientations, and every *hub* `(qi, pre) -> (qo, post)` with `|pre| = |post| <= 2`: a call
enters a right half-tape in state `qi` with the word `pre` just left of the head, and returns in state `qo` one
cell left of those cells, which now hold `post` (busycoq's `sideRL` with hub `(qi, <pre)` / `(qo, post)`).
For every word `w` of length 1 to 9 the program runs one call on `w X`, where `X` is opaque: when the head
enters `X` in `qi` with `pre` on its left, that is a nested call (counted, replaced by the return). The result
is the single-call map `phi(w) = (w', k)` (busycoq: `segRLs tm h (h^^k) w w'`).

Cycles of `phi` are *gears* in the sense of `SOC_Long49b.v`: `n` phase words, one call moves a phase, and a full
turn passes `b` calls on. A fixed point passing 2 calls is a doubler (Long49's `t`), a fixed point passing 1 is a
transparent letter, a cycle of length 2 or more is a digit. Words that split into two shorter letters are dropped.

For hubs that have both a doubler and a digit, the program then runs the real machine from blank tape
(5·10^6 steps), and at every 64th entry of `qi` with `pre` on the left it parses the right half-tape greedily
into gear words. `full` is the fraction of samples where all but at most 10 cells parse, `cov` the mean parsed
fraction. Long49 scores 0.87, the Long49b machine and the two Long56 machines with that hub score 1.00.

```sh
gcc -O2 -o gear gear.c
cut -d' ' -f2 BB6_holdouts_608.txt > all.txt     # the project's 608 list, or any list of machines
mkdir -p out; xargs -P4 -I{} sh -c './gear {} 5000000 > out/{}.txt' < all.txt     # 30 s on 4 cores
python3 mkst.py                       # decisions from the holdout pages
python3 rank.py 40 > results/ranking.txt
python3 cluster.py > results/clusters.txt
python3 seg.py TM qi pre qo post WORD...      # one call on each word, e.g.
python3 seg.py 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC A 1 B 0 0110 0010 1110 110110 1100
python3 show.py TM qi pre STEPS EVERY LETTERS     # parsed right half-tapes along the run
```

## 2. Complement-invariant skeleton screen (`skel.c`)

Eqv_Long45's two machines keep one stack with complementary frames (`0 1^(n+1)` against `1 0^(n+1)`), so their
raw tapes never match and the earlier raw, mirror and block-code screens could not pair them. Run lengths do not
change under complement. At each step where the head visits a new cell, `skel` takes the run-length list of the
trimmed tape, keeps the lengths of runs of 3 or more (not their symbols), and hashes the sequence (the smaller of
it and its reverse, so mirror images match). Sequences with fewer than 4 long runs or fewer than 3 distinct
lengths are dropped. `skmatch.py` pairs machines by shared hashes and marks pairs already in `related.json` or
`equivalences.json`.

```sh
gcc -O2 -o skel skel.c
mkdir -p sk; xargs -P4 -I{} sh -c './skel {} 30000000 > sk/{}.txt' < all.txt     # 35 s on 4 cores
python3 skmatch.py > results/skeleton-pairs.txt
```

## 3. `Gears.v` and `GearLetters.v` (shared gear library)

`Gears.v` is the gear machinery of busycoq's `SOC_Long49b.v` (`gear`, `gear_one`, `pair_digit`, `gear_pair`, `turns`,
`check_gear`), moved unchanged into one file that works for any machine (`Context {tm:TM}`), plus `fixed` (a
one-phase gear: doubler or transparent letter) and `digit` (k calls on a digit pass k/n). Use it in local proofs
instead of copying the lemmas. It is kept here, not upstream, until a proof we send upstream needs it; a prepared
upstream version (which also makes `SOC_Long49b.v` import it) is in the project files, `busycoq-submit/gears/`.

`GearLetters.v` restates `TernGears.v` and `BinDblGears.v` (kept below, since pages link to them) on top of `Gears.v`, one `check_gear` line per letter:
- `Tern`: the table `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` (three open holdouts are this table from
  different starts). Ternary digit `0110 -> 0010 -> 1110` (`gT`, `digit3`), two-phase letter `00110 <-> 11110`
  passing two calls per turn (`gP`, `half`), doubler `110110` (`twice`), transparent `1100` (`pass`), `blank_end`.
- `BinDbl`: `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE`. Binary digit `000 / 010` (`gB`, `bin`), doubler `1110`,
  transparent `01110`, `blank_end`.

Compile inside busycoq's `verify/` at BB6 `1db1e73` (Coq 8.20.1), after building `Individual62.vo` and
`Longitudinal.vo`: `coqc -Q . BusyCoq Gears.v && coqc -Q . BusyCoq GearLetters.v` (under 1 s each).
`Print Assumptions` of `Tern.digit3` and `BinDbl.bin`: closed under the global context.

## 4. `TernGears.v`, `BinDblGears.v` (13 December, standalone)

The first versions of the two letter files, each with its own copy of the gear lemmas from `SOC_Long49b.v`. Same laws
as `GearLetters.v`; they compile without `Gears.v`.
