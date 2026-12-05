# Does busycoq's fractal-in-bouncer recipe fit the four "Chaotic Fractal Type 1" holdouts?

Lead 25 of the 5 December 2026 list: apply the recipe of busycoq's merged `FIBv6.v` and `FIBv7.v` (BB6 branch,
69c20cb) to the four machines the community tracker classes as "Chaotic Fractal Type 1":

| machine | table | partner |
|---|---|---|
| `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` | T1 | mirror of `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` (renamed, other start state) |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | T1 | |
| `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` | T2 | mirror of `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC` (renamed, other start state) |
| `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC` | T2 | |

**Result: the recipe does not fit any of the four.** It has two halves and each one needs a property these machines
lack. Nothing here is a proof that no proof of that shape exists; it is the measured reason the recipe, as written,
cannot be transferred, so that the next attempt does not repeat it.

## The two halves of the recipe

1. **FIBv6 (TM1 `1RB0LB_1LC1LB_1RD1LA_0RE0RE_0RA1RF_---1RD`, TM2, and `Eqv_v2.v`'s
   `1RB1RA_1LC1RE_0LD0LD_0LE1LF_1LA0RA_---1LC`).** The machine is a true bouncer: every sweep crosses the whole tape
   and rewrites it through a fixed finite transducer whose action is a running XOR. Rows of the space-time diagram are
   then iterated prefix-XOR integrals, their parity profiles are coefficients of (1+X)^(-1-t) over GF(2), and an
   induction over epochs 2^k closes the argument.
2. **FIBv7 (TM3 `1RB0LE_1RC1RE_0RD1RC_1LA0LB_1LF0RB_---1LD`).** Every configuration `0^inf <A 1^a 0^inf` with a odd
   returns to another one of the same form. The return is proved by cases on a modulo 6, 18, 27, ..., through a
   bounded number of intermediate families (H, Q, P, T, ...); the one loop with an unbounded number of rounds,
   `Q(1+3n) -> Q(3+4n)`, ends because it lowers the 3-adic valuation (`Q_rank`, `factor_three`).

## Test of the first half: does each sweep cross the whole tape?

`trips.c` counts full round trips: the head touches the right end of the visited tape and then the left end again.
10^9 steps from blank tape (`gcc -O2 -o trips trips.c && ./trips MACHINE 1000000000`, output in
[`trips_1e9.txt`](trips_1e9.txt)):

| machine | full round trips in 10^9 steps | span (cells) |
|---|---|---|
| FIBv6 TM1 `1RB0LB_1LC1LB_1RD1LA_0RE0RE_0RA1RF_---1RD` | 7,697 | 46,167 |
| `Eqv_v2` `1RB1RA_1LC1RE_0LD0LD_0LE1LF_1LA0RA_---1LC` | 7,709 | 46,246 |
| FIBv7 TM3 `1RB0LE_1RC1RE_0RD1RC_1LA0LB_1LF0RB_---1LD` | 92 | 37,503 |
| `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` | 18 | 49,388 |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | 20 | 51,187 |
| `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` | 5 | 75,123 |
| `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC` | 6 | 74,461 |

The FIBv6 machines cross their whole tape thousands of times (span about the square root of the step count, one
sweep per cell gained). The four Chaotic Fractal machines cross it a handful of times: between full sweeps the head
works in one end region (a counter), and the rest of the tape is untouched. There is no per-sweep transducer acting
on the whole tape, so there are no rows to read as GF(2) polynomials. What their sweeps do is unary arithmetic:

- T1: with X(n) = `A> 00 (10)^n 01`, X(4k) goes to X(9k+4) in two events (`(10)^n` becomes `(010)^(n/2-1)` and a
  new block `(10)^(3n/2)`, built one copy per bounce). Multiplying a block length by 3/2 is not GF(2)-linear in any
  fixed encoding of the tape.
- T2: the right end is a stack of countdown units `00^a 01 10 01 11^b` (one copy off a, three onto b per two
  visits, proved in Lean in `1RB1LE_.../lean/Rules.lean`); the left part is a growing row of motif copies that the
  head reads only at the rare full sweeps.

## Test of the second half: does a one-parameter family always come back?

**T1.** The natural family is X(n) (the blank run passes X(400), X(904), X(2038) and then only longer lists).
`xreturn.py` runs X(n) with the shared run-length accelerator (`tools/py/bbtools/rleaccel.py`, exact step counts;
checked against direct simulation for n = 2, 4, 5, 7, 8, 9, 10, 12) until the next X event, 60 s per n
(`python3 xreturn.py 1 59 60`, output in [`xreturn_1_58.txt`](xreturn_1_58.txt)):

- n = 0 mod 4: X(n) -> X((9n+16)/4) after 2 events, for every n tested (asserted by the script).
- the other 43 values of n from 1 to 58: 14 come back (n = 2, 3, 5, 7, 9, 10, 19, 21, 23, 33, 34, 39, 51, 55),
  after 1 to 14 events, to targets with no visible pattern: X(3) -> X(183,682) after 14 events and 5.9·10^10 steps,
  X(10) -> X(30,885), X(34) -> X(20,566), X(51) -> X(22,001), X(5) -> X(400), X(9) -> X(1,198).
- the remaining 29 do not come back within 3·10^11 to 1.3·10^12 steps; their tapes are then lists of 3 to 6 blocks
  with counts up to about 8·10^5, e.g. n = 1: `00 (10)^145172 00 (10)^137342 (01)^170 00 1`.

In FIBv7 the analogous table is short and regular: from blank-tape-like `<A 1^a` with a odd, a = 1..79 comes back
after 1 to 7 events, to a' between 11 and 303 (`fibreturn.py`, direct simulation, output in
[`fibreturn.txt`](fibreturn.txt); FIBv7 proves a return for every odd a). Here the number of events before a return grows with n, the targets show no pattern, and half of the values of n
up to 58 do not come back within the budget. A finite case split modulo a fixed number, as in FIBv7, cannot cover
this family. Any closing family would have to contain lists of blocks of unbounded length, which is DeepMind's
pair-stack reduction (cryptids PR 57, a halts-iff stack machine, no verdict): the open question is the dynamics of
that stack, not the recipe.

**T2.** `runcount.py` counts the runs (maximal blocks of equal 2-cell symbols) on the tape of the blank run of
`1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB`, each time the step count passes another factor of 30
(`python3 runcount.py 1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB 80`):

150 runs at 8.9·10^6 steps, 345 at 4.8·10^8, 890 at 2.8·10^10, 2,350 at 1.8·10^14, 18,744 at 9.3·10^19,
130,547 at 4.8·10^25, 471,016 at 3.8·10^28.

It never decreases at these checkpoints. The tape never comes back to a family with a bounded number of blocks, so
there is no one-parameter family for a FIBv7-style return; the growing left row (copies of a few motifs, in an
irregular order) is part of every later configuration.

## What would be needed instead

- T1: a theorem about DeepMind's pair-stack machine (three modes, separators of 2 and 3): a closed set of stacks
  that excludes the halting top, or a ranking. The X(4k) rule above is one exact branch of it.
- T2: the epoch-to-epoch map (what the full sweep at the end of an epoch does to the left row), which the machine's
  README lists as open.

Files: `trips.c`, `xreturn.py`, `fibreturn.py`, `runcount.py`, and their outputs. Upstream sources read: busycoq BB6 69c20cb
`verify/FIBv6.v`, `verify/FIBv7.v`; cryptids main `Accelerations/StackReduction/M_1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RDHHH.lean`.
