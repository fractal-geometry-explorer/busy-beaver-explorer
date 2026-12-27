# 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---

bbchallenge id 103399. The tape is a stack of number pairs (a, m) = 00 (10)^a 1^m left of the head and a word right of it. On the regular part of the tape three rules and a parity law, proved in Lean, keep the machine from halting; irregular blocks born at the left end can cause a halt, and random starting tapes keep halting at a steady rate. No halt in 1.5e15 steps.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LE |
| B | 0RC | 0RA |
| C | 0RD | 1RF |
| D | 1LD | 1LA |
| E | 0LA | 0LE |
| F | 0LB | --- |

## What it does

Left of the head the tape is a stack of blocks `(a, m) = 0 0 (1 0)^a 1^m`; state B reads the tape to its right.
Away from the left end that tape is a word in `G = 1 0 1 0 1 0 1 1` and `Z = 0 0 0 0`, and the machine is a counter `k`
on top of a run of `q` ones, over a stack of stored counters:

| letter | effect |
|---|---|
| `G` | `k + 1`, `q + 2` |
| `Z`, `k > 0` | the run becomes `q + 1` and a new block `(3(k-1) + 2, 3)` goes on top, storing `k - 1`; then `k = 0`, `q = 3` |
| `Z`, `k = 0` | carry: write `Z^((q+1)/4) G` to the right, take the stored counter `y` back, the 1-run below grows by 1 |

`q + 1 + 2k` stays a multiple of 4, so the carry is always exact. Blank tape on the right is `Z Z Z ...`, which gives the
right end its exact periods 4, 8, 16, ... in the number of visits.

The left end breaks the pattern: when the stack runs out the machine writes blocks with other `a` and `m`, and the words
`1010111` and `1^5`. The rules in `lean/Counter.lean` cover every tape that occurs there too.

### The counter as one map

A fresh counter that reads a word until its carry applies one map to it: `τ(G^a Z t) = Z^a G τ^a(t)`. Counting `k` down to 0
applies `τ` to the rest of the word `k` times, whatever nested counters come and go on the way (`halts_pow`, Lean).
In random tests `τ^(2^j)` first changed letter number `2^j`, for `j` up to 4 (measured, not proved): this is the origin of the powers of two.

### The whole machine as one map

The same holds with the irregular words included. Call the word right of the head `W` whenever one block `(0, 1)` is all that is left of it.
One round later the machine is back in that shape with a new word `Ω(W)`. So the run from blank tape is `Ω(blank)`, `Ω(Ω(blank))`, ...,
and it halts if and only if some round reads `0 1 1`. `Ω` is a letter-by-letter transducer with infinitely many states (products of counters);
`c/omega.cpp` builds the states it needs. The derivation is by hand. Check: the 49 words of the exact run that `rulesim` stops at
(400 bits each, up to round 130) all appear in order among the words of `Ω`.

What this shows:

- The front of the word has almost no memory. If only the first 100, 1,000 or 10,000 bits of the word at round 250 are known,
  they are used up after 42, 98 and 218 rounds; after that only 12 to 17 bits are certain, and these repeat with period 4.
  Everything else at the front comes from ever deeper in the tape.
- So jumping ahead fails: to know the front many rounds later one needs a very long stretch of tape, and
  repeated squaring of `Ω` needed over 24 million states by round 1,024.

## Can it halt?

The halt is B on `0 1 1`. Only `1^5` starts with two 1s. It is written when an open block `(a, m)` reads `0 0 0`, behind a
gap of `m - 2` zeros (`m - 1` if `a = 0`), and gaps are used up four zeros at a time, so a halt needs a gap of 1 mod 4.
From blank tape to step 1,501,846,608,286,163 the gaps mod 4 were 0, 1, 2, 3 in 209, 0, 4,740,207, 1,161 cases.

This is no law. Of 1,000 random short words around the head, 441 were still running at 10^4 steps, 291 at 10^6, 183 at 10^8 and 141 at 10^9: about one in five of the survivors halts per tenfold of steps. (`rulesim --survive 2 1000 1e9`.)
Starting tapes shuffled from this run's own blocks halt as well, even when the order of neighbouring blocks is kept four
deep (282 of 3,000 halted within 10^6 rule steps; scratch test, script not kept). So a closed set of local patterns is not to be expected, which fits the failed deciders below. The blank-tape run has
fewer irregular blocks than the random ones, so its own rate is lower (next section).

Cutting a piece out of the real word shows the same more sharply. Cut between two places with the same C bits, so that every window
of C + 1 bits still occurs in the real word, and go on with `Ω` (`omega splice`, first 3,000 to 5,000 bits kept):

| word of round | C | cuts | rounds | halts | different last words |
|---|---|---|---|---|---|
| 150 | 30 | 5,437 | 627,210 | 90 | 19 |
| 200 | 60 | 1,820 | 169,208 | 13 | 6 |
| 250 | 80 | 2,647 | 146,334 | 6 | 1 |
| 250 | 100 | 236 | 12,780 | 0 | 0 |

(The last row has too few cuts to say anything.) Four of the halts, one of them from C = 80, were repeated with a plain simulation of the machine. So no rule about which windows
of up to 80 bits occur in these words can exclude a halt. The rate is of the order of 10^-4 per round (rough: many of the halts are the same event), and since new
bits keep arriving from the deep there is no visible reason for it to drop to zero.

A memoised simulation (hash-consed tape tiles) does not help: the number of distinct tiles grows about like the step count.

## What is proved

- Lean, kernel only (`lean/Blank.lean`, generated): the halting configurations (`step_none_iff`) and no halt in the first 10,000 steps; with `native_decide`, none in the first 10<sup>7</sup>.
- Lean, kernel only (`lean/Counter.lean`): all the rules above for every count and every surrounding tape, with step counts; the parity law; and that each regular rule leaves the halting question unchanged (`regular`); the closed form of the counter (`Pow`, `halts_pow`).
- C++ (`c/rulesim.cpp`, trusted): no halt in the first 1.5·10<sup>15</sup> steps. Its tape equals a direct run cell for cell at step 1,000,051,193.
- Lean, kernel only (`lean/Rules.lean`, written by `py/rules.py`): the shift rules by which the sweeps cross `(10)^n` and `(01)^n` blocks (states A, B, E), each one flipping the phase of the block (`shift_l_A_10`, `shift_r_B_10`, `shift_l_E_01`).
- C (`tools/c/triage.c`, trusted): no halt in the first 10<sup>9</sup> steps.

Everything else above is measured on runs (heuristic), not proved.

## How likely is a halt?

`c/perturb.cpp` takes the real tape at 10^6, 10^7 and 10^8 steps, changes one block in one of five ways and runs each tape
30 times longer. Of 5,000, 5,000 and 750 tapes, 167, 305 and 36 halted: 2.3, 4.2 and 3.3 percent per tenfold of steps (rough: many changed tapes halt together, so the counts are not independent).
That is far less than the 20 percent of random short words. If the real run behaves like its neighbours, the chance of a halt
is about 3 percent per tenfold. This is an estimate from nearby tapes, not a theorem.

## Open

Whether it halts. The run was stopped at 1.5·10^15 steps because each further tenfold costs ten times as much for the same
small chance. Not done: a proof in Lean that gaps before `1^5` keep their length mod 4.

## Reproduce

```sh
g++ -O2 -march=native -o omega holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/c/omega.cpp
./omega words 16 100                                          # the word after each of the first 16 rounds
./omega forget 250 1000                                       # how long the first 1,000 bits last
./omega splice 150 3000 30 1 3000 50                          # cuts between equal 30-bit windows, 50 seconds
./omega cut 150 180 3244 | ./omega direct 100000000           # H in round 134; plain simulation: halts after 33,304,593 steps
```

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/lean/check.sh
python3 holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/py/rules.py          # rewrites lean/Rules.lean
python3 holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/py/observe.py 1e7 B 6  # the tape at the last moments each end grew
```

```sh
g++ -O3 -march=native -o rulesim holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/c/rulesim.cpp
./rulesim 1e9 state && ./rulesim --tape state   # steps, cells left of the head, tape
g++ -O3 -march=native -o perturb holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/c/perturb.cpp
./rulesim 1e7 st1e7 && ./perturb st1e7 0 1 1000 30   # kinds 0 to 4, seed 1; at 1e8 with 150 tapes
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 24 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: B with 0 under the head, 1 right, 1 two right.

## Pages

- [`pages/holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/explainer.html`](../../pages/holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/explainer.html)
- [`pages/holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/proof-status.html`](../../pages/holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/proof-status.html)
