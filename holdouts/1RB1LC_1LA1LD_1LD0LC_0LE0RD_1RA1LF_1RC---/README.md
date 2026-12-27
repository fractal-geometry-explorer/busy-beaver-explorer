# 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---

bbchallenge id 42011. One of the six-state holdouts of bbchallenge, settled here on 25 December 2026: it halts from blank tape.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LC |
| B | 1LA | 1LD |
| C | 1LD | 0LC |
| D | 0LE | 0RD |
| E | 1RA | 1LF |
| F | 1RC | --- |

Epochs on a stack of blocks. One round of an epoch is proved in Lean for all sizes; the end of an epoch is
described from simulation.

## What it does

Write p = `10110`, q = `10000`, S = `1011`, r = `1000`.

- **Round** (`round`, Lean). From state D at the left end of `0 q 0 p^a S p^(b+1) S q^(c+1) R`, the machine reaches
  state D at the left end of `0 q 0 p^(a+1) S p^(b+2) S q^c R` in 50a + 50b + 287 steps, for every a, b, c and
  every R. One q of the top block becomes a p, and the first p-block gains a p, so the tape grows by 5 cells.
- **Epoch.** The tape after the p-blocks is a stack of q-blocks separated by r (or by S). When the top block is used
  up, the machine walks into the stack, turns the p's back into q's, and builds a new top. The next epoch then starts
  at `D> 0 q 0 S p^3 S q^(c0) r q^(c1) r …` (r-type) or `D> 0 q 0 p S q^(c0) S …` (S-type). The top c0 at
  successive epochs: 3, 9, 25, 50, 102 (S), 306, 414, 829, 1658 (S), 4975, 6641 (step 2,944,031,436). The old entries
  move down unchanged or grow by 3 (829 then 832, 414 then 417). The new top is about twice or three times the old
  one (1658 to 4975 = 3·1658 + 1) or about the sum of the stack: the Collatz-like part.

Each epoch about doubles the tape and costs about four times as many steps, so the tape grows like the square root
of the step count on the left. The right end hardly moves.

## The epoch map (exact on every tape tried; proved in another form, see below)

`py/stackmap.py` (with `c/epoch.cpp`) finds, states and checks the map from one r-type epoch start to the next. It holds
for the shared table, so it covers `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` and
`1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` too.

Let F_k = 2, 3, 5, 8, 13, 21, ... (k = 1, 2, 3, ..., Fibonacci numbers), and let E(k) = `S q^(F_k-2) r E(k-2)` with
E(1) = `S r p`, E(0) = `S p`. An r-type start is

    0 q 0 S p^3 S q^N r ... r q^z r q^y r q^x r E(k)          written  [N; ..., z, y; x, k]

The entries between N and x never change except the deepest one, y. With T the sum of all entries except N and x, one
step (one epoch, or two with an S-type start between) pushes N + 3 as a new entry below the top and does:

| rule | when | tail | new top N |
|---|---|---|---|
| pay | x >= F_k - 1 | x - (F_k - 1), k + 1 | N + T + x |
| pop | x = F_k - 2 | y is used up: x = y + F_k, k | N + T + F_(k+2) - 2 |
| refill | 0 < x < F_k - 2 | x + F_(k-1) + 1, k - 1 | 3(N + T) + x + F_k + 2 |
| touch | x = 0, y < F_k - 2 | y + 1; x = F_(k-1), k - 1 | 3(N + T - y) + y + F_k + 2 |

(k >= 3; pay also holds for k = 1, 2.) A refill is always followed by a pay, so together x goes up by 2 at the same k:
x climbs to F_k - 2 (pop) or to F_k - 1 (pay to x = 0, then a touch), decided by parity. So this is a counter whose
digits are Fibonacci numbers, fed by the oldest stack entries one at a time. The stack is a queue: entries go in at the
top once per step and come out at the bottom once per level, so it never runs empty.

**When x = 0 meets a large entry** (y >= F_k - 2), by direct simulation of every y for k = 3, 4, 5 with a large next entry
z = 90:

- F_k <= y <= F_(k+2) - 4: two epochs. The tail comes back to y + 1; x = 1, k. They push the sum s of the whole queue, then
  about 6s.
- F_(k+2) - 1 <= y <= 2F_(k+2) - 6: three epochs. The tail comes back to y + 1; x = F_(k-1) + 2, k - 1. They push s, about 2s, and then
  about **28s**. Such a last entry is called oversized below.
- y >= 2F_(k+2) - 4: **halt** (ten values of y tried for each k).
- y = F_k - 1 or y = F_(k+2) - 2: **halt** when z is large (z = 90), no halt for some small z (z = 7 with k = 4, 5).
- y = F_k - 2 or y = F_(k+2) - 3: no halt; y is used up and z grows by F_k - 1 or F_(k+2) - 2.

**What keeps the run out of the large halting range, and what does not.** Each step changes P = x + F_(k+1) by a fixed
amount: +1 for pay and refill, 0 for touch, y + 2 for pop. So P is at least the sum of all entries used up, and at x = 0 it
equals F_(k+1). An ordinary new top is at most 3 times the sum of everything pushed before it, plus terms that P covers,
so at x = 0 an ordinary next entry is at most about 3F_(k+1). A halt needs 2F_(k+2) - 4, about 3.236 F_(k+1). An oversized
entry is 7 times the sum before it (28s after s, s and 2s). For it the bound fails: **if an oversized entry is read while k
is low, the machine halts.** An earlier version of this section missed the oversized entries and gave the chance of a halt
as below 10^-5000. That was wrong. See "Oversized entries" below.

**The coincidences.** The exact values y = F_k - 1 and F_(k+2) - 2 can also halt. In the first 12,000 entries of each of the
three runs x = 0 met a large entry 54, 505 and 380 times (in the order `A`, `E`, `C` of the start states), with y/F_k at
most 3.71, and no coincidence. A later one has chance about 1/F_k at each meeting, below 10^-5000 in all (heuristic).

    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/stackmap.py rules 1 20      # random tapes, whole tape compared, k = 3..8
    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/stackmap.py real            # the three real runs, about 15 s
    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/stackmap.py tail 300        # 300 map steps of each real tail, large entries cut
    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/stackmap.py large 4 90      # x = 0 under every y up to the halting range
    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/stackmap.py far 12000       # the map alone, 4 s

## Oversized entries: all three machines halt (25 December 2026)

**The halts are Lean theorems** (`blank_halts0`, `blank_halts1`, and `blank_halts2` for this machine, whose halt comes later than this table goes; see "It halts" in
[the README of `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`](../1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/README.md)). The numbers in this table, and the row of this machine,
come from a program on top of the epoch map (`py/oversized.py`; its docstring gives the method) and are not proved.

| start | machine | oversized entries read | read near the bound | result |
|---|---|---|---|---|
| A | this one | 12, up to entry 5.2·10^249 | 5 | no halt so far; **halts** at a later one, pushed after 272 million entries are read (see "Where it halts") |
| C | `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | 10 | 2 | **halts reading entry 2.87·10^250** (pushed while entry 561 was read), y = 1.138 times the bound |
| E | `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` | 24 | 10 | **halts reading entry 1.42·10^3890** (pushed while entry 8,622 was read), y = 1.571 times the bound |

The machine would make about 10^(2.6·10^250) steps from state C and about 10^(1.3·10^3890) from state E.

How the entry can be computed without running that far: the first few hundred (for E, 9,000) entries, as exact integers,
fix where the oversized entries are pushed. Between two events the pushed tops are alternately 3 and 1 times the sum s so
far with one parity, so the logarithm of entry 10^250 is known to hundreds of digits. When the level k is far above the
entry read, reading is periodic and can be jumped over. In a long stretch of even entries where the entries have caught up
with k, **the state of the counter before each pair of entries is a function T(s), constant on 16 intervals of
log_phi(s) mod 6, or the same function shifted by 3 levels**. `py/section.py` proves this by a finite check in Q(sqrt 5).

What the program rests on:

- the epoch map, whose rounds are proved in Lean except at three exact sizes of the first block (v(m+1) + 1, v(m+3) and
  2v(m+3) - 1, see below);
- that no comparison is close enough for the lower-order terms or the rounding to matter, and that none of the exact
  sizes occurs. The script asserts this. Single comparisons are off by at least 3·10^-6 (relative). For the long stretches
  it bounds the distance from below by a continued-fraction argument (Baker-Davenport): at least 2^-67 where 2^-(10^18)
  would be enough, and similar in all other stretches;
- the script itself. It is an ordinary program, not checked by a proof assistant.

Checks: level and parity agree with a direct run of the map (`c/far_map.cpp`, rounded sizes, exact parities) at 21, 23 and 23
random entries up to number 790,000,000 for A, C and E, of which 0, 10 and 1 were near the bound. The direct run also reads
C's first oversized entry, number 1,344,249,414, far below the bound, as computed. The results do not change with the number
of entries taken as exact integers (700 and 2,500 for A, 700 to 2,300 for C, 9,000 and 9,500 for E, the last with an earlier version of the script).

    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/epoch_map.py test 150
    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/oversized.py run C 700       # 2 s;   run A 700 takes 2 s, run E 9000 takes 2 min
    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/section.py                # the finite check for T
    g++ -O2 -o far holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/c/far_map.cpp && ./far C 100000000 7000000 | grep '^[0-9]' > pts && python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/oversized.py probe C pts

## It halts (25 December 2026)

**Lean theorem `blank_halts2` in [`lean/arith/halt/Halt2.lean` of `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`](../1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/lean/arith/halt/Halt2.lean): this machine
halts from blank tape.** It rests on the three standard axioms and `native_decide` for two closed computations: the run from blank tape to
the first round start, and `check2 .. = true` (about 9 minutes on 4 cores and 10 GB of memory). See "The third machine" in
[that folder's README](../1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/README.md) for how the proof goes. The next section is the computation that found the halt.

## Where it halts

**The machine halts** at the oversized entry pushed while entry 272,334,777 is read, if not already at the one
pushed at 272,334,763. The number of that entry in the queue has 122,971,397 digits, and it is
1.41 times the bound when it is read. The block number is from this computation and not part of the Lean theorem.

After the first 12 oversized entries (pushed while entries up to 558 are read) the next four come at entries 272,334,763, 769, 777 and
783. A run of the map from the start to there is short (`c/far_phases.cpp`, 2 minutes), and what the counter does when it reads the
entries pushed there needs only the last climb before each of them (`py/far_halt.py`; its docstring gives the four steps):

- **Entry numbers are exact.** x + F(j+1) grows by 1 with every push that uses up no entry, so the number of entries pushed is
  x + F(j+1) minus the sum of the entries read, up to small terms. The sum of the first 272,334,777 entries is a sum of shifted small
  numbers (`c/entry_sum.cpp`, 4 s; checked modulo 2^61 - 1).
- **The state follows from the size.** When the counter has caught up with the entries, its level is T(size) or T shifted by 3
  (`section.py`). The size enters modulo 6 levels, so log 2 / log phi is needed to 410,000,000 bits (`c/log_phi2.c`, 6 minutes;
  two formulas agree).
- **The shift follows from a parity**: level + x + F(level + 1) + the sum of all entries so far is constant modulo 2 along a run.

Checks: with the same program the 12 oversized entries of this machine, the 10 of C and the 24 of E come out as in `oversized.py`,
the two halts (proved in Lean) included. The entry pushed at 272,334,769 (if the first does not halt the run) and the one at 272,334,783
would be read far below the bound; for the first one the state was not computed.

    cd holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---
    g++ -O3 -march=native -o far_phases c/far_phases.cpp && ./far_phases A 272334784 272334741 272320000 > phases.txt      # 2 min
    g++ -O2 -o entry_sum c/entry_sum.cpp -lgmp && ./entry_sum A 272334777                          # 4 s, needs GMP
    gcc -O2 -o log_phi2 c/log_phi2.c -lflint -lm -lgmp && ./log_phi2 410000000 u.bin 1             # 6 min, needs FLINT 3
    python3 py/far_halt.py A phases.txt u.bin 410000000 272334777                                  # 30 s, needs gmpy2

## Does it halt?

Yes. The halting transition is F1. F is entered only from E1 (`1LF`), so a halt needs E on a 1 with a 1 to its left. A
round never does that, so the halt comes at the end of an epoch. By the epoch
map it needs an oversized entry read while the level is low (or a coincidence). This run passes its first 12 oversized
entries, and a later one halts it (see above).

## Files

- `lean/Rules.lean`: `round`, generated by `py/gen_rules.py` (`bbtools.symtm`).
- `c/tok.c`: prints the tape at events (here: state D at the left end), tokenized into the words p, q, S, r.
- `py/epoch_map.py`: the map with the exact tops of all cases; `py/oversized.py`, `py/section.py`, `py/far_halt.py`: the computations above;
  `c/far_map.cpp`: the map followed entry by entry.
- `c/epoch.cpp`, `py/stackmap.py`: one epoch by direct simulation, and the epoch map with its checks.

## The ordinary rounds are proved (25 December 2026)

The five ordinary kinds of round are proved in Lean for every level, counter and list of blocks: see "The ordinary rounds
are proved" in [`lean/` of `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`](../1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/README.md), whose table is this one in a mirror. From blank tape this machine can halt only after a hard round, a
used-up counter in front of a first block that is too large (`main2`, with `native_decide` for the 735,198,450 steps to the
first round start). This run has no hard round in its first 20,000,000 rounds, by which time the last block has about
6.2 million digits (`py/roundmap.py far` there, Python).

The hard rounds and the halt are proved too, except for three exact sizes of the first block: see "The hard rounds and the
halt are proved" there. So a run of rounds from the start to a block that is too large proves a halt from
blank tape (`halt2` in `Reach.lean`).

## Status

**Halts from blank tape** (Lean theorem, see above). Also in Lean: `step_none_iff`, no halt in 10,000 steps by the kernel and in 10^7 by `native_decide` (`lean/Blank.lean`),
and `round` (`lean/Rules.lean`, kernel). C (`tools/c/triage.c`): no halt in 10^9 steps.

## Pages

- [`pages/holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/explainer.html`](../../pages/holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/explainer.html)
- [`pages/holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/proof-status.html`](../../pages/holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/lean/check.sh
holdouts/1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/lean/arith/check.sh halt/Halt2.lean     # the halt; fetches mathlib
PYTHONPATH=tools/py python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/gen_rules.py
gcc -O2 -o tok holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/c/tok.c && ./tok 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC--- 300000000 at D L p=10110,q=10000,S=1011,r=1000 10000000 | grep -E 'D> 0 q 0 (S p\^3|p) S q'
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---`](../1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F; it is this table started in state E
- [`1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`](../1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->
