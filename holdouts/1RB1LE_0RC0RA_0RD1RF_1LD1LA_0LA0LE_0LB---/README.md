# 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---

bbchallenge id 103399. The tape is a stack of number pairs (a, m) = 00 (10)^a 1^m left of the head and a word right of it. On the regular part of the tape three rules and a parity law, proved in Lean, keep the machine from halting; irregular blocks born at the left end can cause a halt, and random starting tapes keep halting at a steady rate. **It halts, in round 2,774, after about 4.8·10^20 steps: a Lean theorem (`halts_from_blank`, `lean/End.lean`), kernel-checked lemmas plus ten statements evaluated by compiled Lean code. The step number is an estimate and not part of the theorem.**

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
- So jumping many rounds ahead at once fails: to know the front many rounds later one needs a very long stretch of tape, and
  repeated squaring of `Ω` needed over 24 million states by round 1,024.

## The halt (28 December 2026)

`c/omegafast.cpp`, started from blank tape, finds the halt (B on `0 1 1`) in round 2,774. The word after round 2,768 has 32,130,296,343 cells, so the halt comes after about 4.8·10^20 steps
(estimate: 0.462 times the square of the length, as in the exact run to 8.6·10^12 steps). The halt itself is near the front of the tape: the first 1,000 cells of the word after round 2,752, kept in
`c/word2752.txt`, are enough.

What was checked:

- **The last part, by the machine table alone.** `c/plainhalt.cpp` starts from those cells with blank tape behind them and halts after 1,028,688 steps. With 60 other random rows of `G` and `Z` behind the first 400 cells or more, it halts too, always in the
  22nd round after 2,752.
- **The whole run, twice.** The second run started from blank tape again, with other block sizes, another table size, 16 instead of 32 rounds in the pipeline and a trap on number overflow. The words after rounds 2,560 (15,536,689,159 cells) and 2,752 (29,262,600,135 cells) are the
  same, and so is the halt in round 2,774. The first run was made in several parts.
- **Against the exact rule simulator.** `c/rulesim.cpp`, from blank tape to step 8,610,933,146,699, ends with the word of round 896, all 4,315,015 cells equal.
- **Irregular places of the late word.** Windows of 4,000 letters around each of the 51 irregular places of the word after round 2,752, run for 80 rounds: the same words, and the same 15 halts, as a plain simulation of the machine.
- **The polynomial steps.** Random rows of counters of total size 64 to 1,000,000 read up to 2^20 letters at once with the same result as letter by letter (`omegafast row`); at size 109,000,000, 2^26 letters at once agree with blocks of 2^16.

- **The blocks above the halting one.** The program sees the halt in a lower block before the blocks above it have ended; the machine gets there only if they do end. `omegafast above` checks this: at cell 262 of the word after
  round 2,773 seven regular counters stand above the halting block, and all of them end.

**What is proved in Lean** (kernel, `lean/Words.lean`, `lean/RowLaw.lean`, `lean/Rows.lean`, `lean/Halt.lean`):

- `act_ok`, `feed_ok`: the element rules, for every block length and tape, follow the machine, and writing zeros early is safe. `round_ok`, `round_halts`: what they compute is a whole round of the machine, or its halt.
- `rows_ok`: a row of counters reads the letters `G` and `Z` as the simple counters of `RowLaw.row` do, and `RowLaw.law` is the polynomial law for them, for every row and letter. `RowLaw.ext`: size and polynomial determine the row.
- `halts_of_rounds`: if the rounds from the blank word reach a halt, the machine halts from blank tape. The executable model gives the same first 100 words as the C++ program. `late_halts` (compiled code): from the first 400 cells of
  `c/word2752.txt` with blank tape behind them the machine halts.

## The proof in Lean (28 December 2026)

`theorem halts_from_blank : HaltsFromBlank` (`lean/End.lean`) runs all 2,774 rounds inside Lean, with a second program, written in Lean and proved:

- **Rows, many letters at once** (`RowFast.lean`, proofs in `RowPoly.lean` and `RowOk.lean`). `read_ok`: a row reads a number of any length, whose bits are the letters, by halving down to blocks of 256 letters, and
  becomes the row that the law for single letters gives.
- **Irregular elements** (`Chains.lean`, `Fast.lean`, `FastOk.lean`). An element that is no regular counter reads one to three letters at a time with the slow, proved program `feedX`; the answers are kept in a table, and every entry
  of the table carries its proof.
- **Whole rounds** (`FastRound.lean`, `FastWord.lean`). A word is a stream of pieces; every round is a task that reads the stream of the round before it, so many rounds run side by side. `iter_ok`: rounds that come out without a failure
  are rounds of the machine. `run_ok`: from one given word to another. `last_ok`: the round that halts, with all elements above the halting one ending.
- **Ten parts** (`Part1.lean` to `Part10.lean`), from blank tape over the words after rounds 1,944, 2,116, 2,340, 2,468, 2,560, 2,640, 2,688, 2,720 and 2,752 to the halt. The words come from `c/omegafast.cpp` as plain values (`LoadWord.lean`); nothing
  is assumed about them, because each part proves that the machine gets from one to the next. They take up to 610 MB each and are not in the repository.

Each part is one statement evaluated by compiled code (`native_decide`); the rest is checked by the kernel. Axioms: `propext`, `Classical.choice`, `Quot.sound` and one `native_decide` axiom for each of the ten parts. The parts took 4.6 hours on 4 cores and up to 13 GB of memory.

```sh
cd holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---
c/run_states.sh /tmp/states          # the saved words, about 2 hours
lean/long.sh /tmp/states             # the ten parts and End.lean, about 4.6 hours
```

The C++ program and the older checks:

```sh
cd holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/c
g++ -O2 -o plainhalt plainhalt.cpp && ./plainhalt < word2752.txt                       # halts after 1028688 steps
g++ -O3 -march=native -w -pthread -o omegafast omegafast.cpp && ./omegafast run 4e10 32   # HALT in round 2774; about 100 minutes on 4 cores
g++ -O3 -march=native -w -pthread -fsanitize=signed-integer-overflow -fsanitize-undefined-trap-on-error -DMINSEG=128 -DLETTERS=2 -DWIDE=3 -DSMALL=128 -DPIECES=200 -o omega2 omegafast.cpp
./omega2 run 4e10 16                                                                   # the second run; its state is after round 2,768
./omegafast above state 5                                                              # the blocks above the halting one all end
```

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

## Rounds as polynomial arithmetic (27 December 2026)

`c/omegafast.cpp` computes whole rounds `W -> Ω(W)` in a time that grows about like the length of the word, not like the number of steps. A tenfold of
steps then costs about three times as much, not ten.

**The counters form a simple group.** Let `s_a` be a counter that has already read `a` letters `G`: `s_a(G t) = Z s_(a+1)(t)` and `s_a(Z t) = G τ^a(t)` with `τ = s_0`.
Put `v = τ^(-1) s_1`, that is `v(G t) = G v(t)`, `v(Z t) = Z τ(t)`. Then `s_a = τ v^a`: both send `G^i Z t` to the same word, because `v^a(G^i Z t) = G^i Z τ^a(t)`.
The element `c = τ v^(-1)` satisfies `c² = 1`, and its conjugates `c_i = v^i c v^(-i)` commute with each other. So a product of counters is `v^n`
times a product of some `c_i`, which is the same as a number `n` and a polynomial `P` with coefficients 0 and 1 (the lamplighter group). In these terms, with `d = P(1)`,
one letter does this:

- the letter is swapped if `d = 1`; let `i = 1` if `Z` is read and `e = 1` if `Z` is written;
- `n' = n + e - i` and `P' = (x^e P + e + i x^(n')) / (1 + x)`.

`m` letters together divide by `(1 + x)^m`, and for `m = 2^k` that is `1 + x^m`: the letters written depend only on `P` modulo `1 + x^m`, and everything is
done with shifts and exclusive ors of 64-bit words, by halving. The program checks that every division is exact. A row `s_(a1), s_(a2), ...` can be read back from `(P, n)`.
`py/polylaw.py` compares the law with the plain definition of `s_a` on random rows and words. 

The law is proved in Lean for rows (`lean/RowLaw.lean`, by induction on the row). Proof (by hand) that `c_i² = 1` and that the `c_i` commute, by induction on the length of the word. Since `τ = c_0 v`, `τ^i = c_0 ... c_(i-1) v^i`. On a word starting with `G`, `c_i`
writes `Z` and goes on as `τ^i τ v^(-i) = c_0 ... c_i v`; on `Z` it writes `G` and goes on as the inverse, `c_(-1) c_0 ... c_(i-1) v^(-1)` up to order. So `c_i c_j` keeps the first letter and goes on as
the product of `c_(-1) ... c_(i-1)` and `c_(-1) ... c_(j-1)` after `G` (indices one higher after `Z`). On shorter words these commute and have square 1, so the product does not depend on
the order of `i` and `j`, and it is 1 for `i = j`. (For negative `i` the product `c_0 ... c_i` is read as `(1 + x^(i+1)) / (1 + x)`.) The law for one letter follows by adding up these terms.

**The irregular words.** Outside the letters `G`, `Z` the word has only a few dozen irregular places (about 100 to 140 pieces at 10^17 to 10^18 steps), closer together at the front.
An irregular place turns one counter in the row into another block, and this defect moves slowly along the row. The program follows each defect with the
exact block rules of `c/omega.cpp` (with a table of answers for 3 letters at a time) and treats the counters between defects as polynomials.

**Checks.** The words are the same as those of `c/omega.cpp` in all of the first 330 rounds; the word of 799,126 cells at step 294,420,070,683 is the same as the tape of
`c/rulesim.cpp`; two versions with different block sizes and splitting give the same word at round 1,864 (274,932,335 cells). It finds the known halt of `cut 150 180 3244` in round 134,
and three further halts of cut words in rounds 62, 78, 78 were repeated by a plain simulation.

**Result.** The run from blank tape halts in round 2,774, after about 4.8·10^20 steps; see “The halt”.

The rate of halts of cut words does not seem to fall with the size: 7 of 400 cuts at round 300 (30-bit windows, 200 rounds each) and 8 of 200 at round 420 (40-bit windows, 150 rounds each) halt,
about 1 to 3 in 10,000 rounds. A tenfold of steps takes about 250 rounds, so the chance of a halt per tenfold is a few percent, as estimated below from changed blocks.

```sh
g++ -O3 -march=native -w -pthread -o omegafast holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/c/omegafast.cpp
./omegafast words 330                  # the word after each round, as omega words
./omegafast run 2.7e8                  # to about 3e16 steps, a minute or two on 4 cores; state in ./state
python3 holdouts/1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/py/polylaw.py
```

## What is proved

- Lean, kernel only (`lean/Blank.lean`, generated): the halting configurations (`step_none_iff`) and no halt in the first 10,000 steps; with `native_decide`, none in the first 10<sup>7</sup>.
- Lean, kernel only (`lean/Counter.lean`): all the rules above for every count and every surrounding tape, with step counts; the parity law; and that each regular rule leaves the halting question unchanged (`regular`); the closed form of the counter (`Pow`, `halts_pow`).
- Lean, kernel only (`lean/Words.lean`, `lean/RowLaw.lean`, `lean/Rows.lean`, `lean/Halt.lean`): the rounds, the element rules and the polynomial law of `c/omegafast.cpp`, see “The halt”.
- C++ (`c/omegafast.cpp`, trusted): a halt in round 2,774, about 4.8·10^20 steps, and none before.
- C++ (`c/rulesim.cpp`, trusted): no halt in the first 1.5·10<sup>15</sup> steps. Its tape equals a direct run cell for cell at step 1,000,051,193.
- Lean, kernel only (`lean/Rules.lean`, written by `py/rules.py`): the shift rules by which the sweeps cross `(10)^n` and `(01)^n` blocks (states A, B, E), each one flipping the phase of the block (`shift_l_A_10`, `shift_r_B_10`, `shift_l_E_01`).
- C (`tools/c/triage.c`, trusted): no halt in the first 10<sup>9</sup> steps.

Everything else above is measured on runs (heuristic), not proved.

## How likely is a halt?

`c/perturb.cpp` takes the real tape at 10^6, 10^7 and 10^8 steps, changes one block in one of five ways and runs each tape
30 times longer. Of 5,000, 5,000 and 750 tapes, 167, 305 and 36 halted: 2.3, 4.2 and 3.3 percent per tenfold of steps (rough: many changed tapes halt together, so the counts are not independent).
That is far less than the 20 percent of random short words. If the real run behaves like its neighbours, the chance of a halt
is about 3 percent per tenfold. This is an estimate from nearby tapes, not a theorem. (Written before the halt was found.)

## Open

A Lean or Rocq theorem that it halts from blank tape. By `halts_of_rounds` it is enough to evaluate the 2,774 rounds in the proof assistant. That needs the halving step for many letters proved and a fast version of the rounds:
in C++ the run takes 100 minutes on 4 cores.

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
