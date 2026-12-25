# 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---

bbchallenge id 42011. One of the six-state holdouts whose halting from blank tape is open.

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

## The epoch map (observed, exact on every tape tried)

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

- F_k <= y <= 2F_(k+2) - 5, except the two values below: the tail comes back to y + 1; x = 1, k. Same as a touch and a pay.
- y >= 2F_(k+2) - 4: **halt** (ten values of y tried for each k).
- y = F_k - 1 or y = F_(k+2) - 2: **halt** when z is large (z = 90), no halt for some small z (z = 7 with k = 4, 5).
- y = F_k - 2 or y = F_(k+2) - 3: no halt; y is used up and z grows by F_k - 1 or F_(k+2) - 2.

**The large halting range is out of reach** (argument on the map, not formalized). Each step changes P = x + F_(k+1) by a
fixed amount: +1 for pay and refill, 0 for touch, y + 2 for pop. So P is at least the sum of all entries used up, and at x = 0 it
equals F_(k+1). A new top is at most 3 times the sum of everything on the stack plus x + F_k + 2, so an entry is at most
about 3 times the sum of the entries pushed before it, and at x = 0 the next entry is at most about 3F_(k+1). A halt
needs 2F_(k+2) - 4, about 3.236 F_(k+1).

**What is left is a coincidence**: x = 0 at the moment the next entry is exactly F_k - 1 or F_(k+2) - 2. The map alone can be
followed far (`far`: entries exact, the climbs of x in one jump). In the first 12,000 entries of each of the three runs
(k about 26,000, about 2^18000 epochs) x = 0 met a large entry 54, 505 and 380 times (in the order `A`, `E`, `C` of the
start states), with y/F_k at most 3.71 (5.24 needed), and no coincidence. Large entries come in clusters: entries grow by
a factor 8 per two entries, and k grows by 2 or 8/3 per entry over long stretches, depending on the parity of the entries,
against log 8 / (2 log 1.618) = 2.16 needed to keep up. A coincidence has chance about 1/F_k at each meeting, so the chance
that any of the three ever halts is below 10^-5000 (heuristic). Excluding it for good needs a proof that a number built
from powers of 8 never equals a Fibonacci number minus 1 or 2 at such a moment. No congruence mod 2, 3, 4, 5, 7, 8 or 9
rules it out: the differences take the residue 0 for each of these moduli.

    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/stackmap.py rules 1 20      # random tapes, whole tape compared, k = 3..8
    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/stackmap.py real            # the three real runs, about 15 s
    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/stackmap.py tail 300        # 300 map steps of each real tail, large entries cut
    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/stackmap.py large 4 90      # x = 0 under every y up to the halting range
    python3 holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/py/stackmap.py far 12000       # the map alone, 4 s

## Does it halt?

The halting transition is F1. F is entered only from E1 (`1LF`), so a halt needs E on a 1 with a 1 to its left. A
round never does that, so a halt could only come at the end of an epoch. By the epoch
map it needs an exact coincidence between a stack entry and a Fibonacci number. Open.

## For later

- Prove the four rules of the epoch map for all sizes (Lean). The induction is on the levels E(k).
- The coincidence question above is the whole of the halting question, if the map is right.
- `bbtools.cycles` with block size 5 accelerates the run (3·10^9 steps in under 100 s). Its cycle rules are about
  120 KB of Lean each, so none are kept here.

## Files

- `lean/Rules.lean`: `round`, generated by `py/gen_rules.py` (`bbtools.symtm`).
- `c/tok.c`: prints the tape at events (here: state D at the left end), tokenized into the words p, q, S, r.
- `c/epoch.cpp`, `py/stackmap.py`: one epoch by direct simulation, and the epoch map with its checks.

## The ordinary rounds are proved (25 December 2026)

The five ordinary kinds of round are proved in Lean for every level, counter and list of blocks: see "The ordinary rounds
are proved" in [`lean/` of `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`](../1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/README.md), whose table is this one in a mirror. From blank tape this machine can halt only after a hard round, a
used-up counter in front of a first block that is too large (`main2`, with `native_decide` for the 735,198,450 steps to the
first round start). This run has no hard round in its first 20,000,000 rounds, by which time the last block has about
6.2 million digits (`py/roundmap.py far` there, Python). What a hard round does is observed, not proved.

## Status

Open. Lean: `step_none_iff`, no halt in 10,000 steps by the kernel and in 10^7 by `native_decide` (`lean/Blank.lean`),
and `round` (`lean/Rules.lean`, kernel). C (`tools/c/triage.c`): no halt in 10^9 steps.

## Pages

- [`pages/holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/explainer.html`](../../pages/holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/explainer.html)
- [`pages/holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/proof-status.html`](../../pages/holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/lean/check.sh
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
