# 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD

bbchallenge id 3919. One of the six-state holdouts whose halting from blank tape is open (group G11).

Family **G11-H** (base 3/2, `1RB0LA_0RC---`), a single machine in this batch.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LA |
| B | 0RC | --- |
| C | 1RD | 0LE |
| D | 0LC | 0RE |
| E | 1RF | 0RB |
| F | 1LA | 1RD |

## What it does

- **Right side: a counter in base 3/2.** At right-end visits the right part is a word in `10`, `110`, `1110` with a
  fixed tail. Between consecutive right-end extensions the busiest cell turns about 1.5 times as often as the time
  before: 285,018, 427,933, 641,487, 962,206, 1,443,670 from step 139,644,038, then again 641,553, 962,401, 1,443,533,
  2,165,391, … after a restart (`ymax.c`). Factor 3/2 per new cell: the numeration of Collatz-like machines.
- **Left side: slow and irregular.** 202,215, 1,789,546, 4,800,410, 8,534,372 turns between left-end extensions at
  steps 21,310,616, 126,868,352, 364,736,478, 899,271,976.
- **Where it can halt.** Only B reading 1; B is entered from A0 (1RB) and E1 (0RB), 9·10^7 and 2·10^7 uses in 10^9
  steps, always followed by a 0. No rare transition.

**Second round: the factor is exactly 3/2 per 3 cells.** Turns of the head per cell between steps 3·10^8 and
3.1·10^8 (`../1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/c/ahist.c M 300000000 310000000`): the busiest cell is cell 108 (counted from
the start cell; 201,806 turns), and from it rightwards every third cell has 201,806, 134,539, 89,692, 59,794, 39,862,
26,574, 17,718, 11,813, 7,876, 5,248, 3,498, ... turns, ratios 1.4999-1.5000: each 3 cells further right are visited
exactly 2/3 as often, as in a counter in base 3/2 (each digit passes on 2 carries for every 3 it receives). Far to
the left the turns halve every 4 cells (5, 10, 20, 40, 81, 164, 324 at cells -3, 1, 5, ..., 21): a binary counter.
Read as words `1^d 0` the right part right of the engine has digits d = 0, 1, 2 (e.g. at step 300,000,102:
`0 0 0 | 0 1 2 0 1 1 0 1 0 2 2 2 0 1 1 0 1 1 0 1 2 0 1 0 1 1 0 2 1 ...`), and an event at the engine rewrites a
variable-length prefix of it (`012` -> `22`, `2201` -> `10102`, ...), so the digits are not at fixed cells: the
increment rule of this base-3/2 numeration is not decoded yet.

## Status

Open. No halt in the first 10^10000 steps (`lean/RoundLong.lean`, `native_decide`; the Python run `py/rounds.py` reached 10^4809). Lean, kernel: the machine never halts if every round word is a row of tokens with at most one defect (`never_halts_of_shape`, `lean/Safe.lean`), checked for the first 2,000 rounds. Lean, kernel only: the halting configurations and 10^4 steps (`lean/Blank.lean`), the sweeps of the run
(`lean/Rules.lean`). `native_decide`: 10^7 steps. C: no halt in 10^11 steps.

## Next steps

Read consecutive events at cell 108 (state E) as words `1^d 0` and find the rewriting of the prefix (it should be
the carry of a base-3/2 counter: three units in, two out). 
Find the digit values of `10`/`110`/`1110` and the carry rule of the right counter, and what a left-end visit does to
it; then state the Collatz-like map, if that is what it is.

## Ninth round (27 December 2026): 10^10000 steps in Lean

`lean/RoundRun.lean` is a proved version of the round simulator `py/rounds.py`. `go` makes `k` calls on a word: a row of
doublers passes on `2^n k` calls (`dbls_sound`), a row of up to 39 digits changes only with `k` modulo `3^39` and passes on
`2^39` calls for every `3^39` (`digs_sound`), a port takes its first call by the rules of `Letters.lean` and `PortsGen.lean`
and the others as the tokens it leaves (`port_calls`), and a `0` becomes `1`. So one round is one walk over the word.
`lean/Timed.lean` (written by `py/timed.py`) restates the letters and ports with a lower bound on the steps of a call: one
more than its nested calls take together. `rounds_sound`: the sum is a number of steps made without a halt.
`lean/RoundLong.lean` (`check_long.sh`, 3.5 minutes): 16,700 rounds, 10^10000 steps. Every round adds a factor of about 4, and the
time grows a little faster than the square of the number of rounds.

## Eighth round (27 December 2026): never halts, if one defect is all there is

`lean/Ports.lean`, `lean/PortsGen.lean` (written by `py/portgen.py`), `lean/Safe.lean`; all kernel, axioms `propext`
and `Quot.sound` only.

- **Ports of every length.** The six port families `1011(011)^m010`, `1011(011)^m011000`, `1011(011)^m0110010` and
  `111(011)^m010`, `111(011)^m011000`, `111(011)^m0110010`, for every m and any word behind them, plus the short cases
  `1011000`, `111000`, `1110010` in `Letters.lean`. Each leaves doublers and digits (for example
  `1011(011)^m010 -> 1010 110 (010)^m`) and makes one or two nested calls.
- **One defect is harmless** (`main`). Any number of calls on a row of tokens (`1010`, `100`, `010`, `110`) followed by
  blank tape, with one defect `10`, `0` or `1` anywhere in it, returns. The proof is an induction along the row: every
  case is either a re-reading of the same cells, or `0` taking a call by becoming `1`, or a port in front of a run of
  `110`; gears in front of a safe tape keep it safe (`gears`), and a port only needs its nested calls plus what the
  tokens it leaves pass on (`safe_port`).
- **Conditional theorem** (`never_halts_of_shape`). If every round word is such a row (tokens, at most one defect,
  tokens, blank tape: `Shape`), the machine never halts from blank tape.

What is not proved is the hypothesis: that the round map keeps the shape. `python3 py/shapeall.py 2000` checks it for
rounds 0 to 1,999 (40 s): every word reads with at most one defect. Random words of the shape can lose it (an extra
`1` appears when a `0` gets exactly one call, about 2% of random words in one round), so the real run must avoid that,
which is the 3/2-counter question left open.

## Seventh round (27 December 2026): the defect and its rules

`py/defect.py`. A round word holds doublers `1010` and digits `100`, `010`, `110`, and one defect of one or two cells:
H = `10`, Z = `0` or O = `1`. With k calls arriving at the defect:

    H D -> D H     2k              Z D -> c+k H   p(c,k)          O D -> b+k H   p(b,k)
    H a -> D Z     2k              Z a -> c+k Z   p(c,k)          O a -> b+k Z   p(b,k)
    H c -> a+k H   p(a,k)          Z c -> D       2(k-1)          O c -> D       2k

Here x+k is the digit moved k phases on and p(x,k) is what it passes on meanwhile. All of these except Z c -> D are
re-readings of the same cells (`10 010 = 100 10`, `0 1010 = 010 10`, ...). The defect is a shift in how the cells
group into tokens, and the gears do the work. The machine itself does something new in only two places:
- an absorber before `010` takes one call and the pair becomes the doubler `1010`, so the defect disappears;
- a defect before a run of `110` digits reads it as a port `1011(011)^m010`.

A port, followed by X = `100`, `1010` or `010`, again leaves doublers and digits, then the defect Z, H or none, with
one exact count. This was checked for runs up to 7 long and counts from 2 to 40 (a single call on Z only flips it to
O). So the defect moves right through the doubler zone and either vanishes at a `010` or reaches the counter, where
blank cells absorb it. For a proof, what remains is the port rule for every m in Lean, the fixed start of the word
(`1010 1010 100`, where counts are small), and putting the table together into an invariant.

## Sixth round (27 December 2026): the digit zone is a counter

`py/counter.py`: the right part of each round word is the state of a single base-3/2 counter that started blank. A
blank digit `000` absorbs its first call and becomes `100`; then it is the gear `100 -> 010 -> 110` passing 1, 0, 1.
After N calls in total a digit shows phase (N-1) mod 3 and has passed V(N) = (N-1) - floor(N/3) calls on. The word
ends in the digit that has had one call. Walking left, a digit's phase and the next digit's count fix its own count,
but only if a parity condition holds (V(3q+1) is even, V(3q) and V(3q+2) are odd). It holds for every digit up to the
doubler zone: 150 digits in round 50, 302 in round 100, 828 in round 250, where random digits would fail about every
second digit. The counts are huge (about 2^486 at the left of the counter in round 250).

So the counter part can never halt, for any number of calls: `chain_calls` in `lean/Counter.lean` proves that any number of calls on a row of digits followed by blank tape returns and leaves such a row (kernel), and the "calls that
reach the end" of the fifth round are just this counter carrying into fresh digits; no budget argument is needed for
them. What is left for a proof is the doubler zone (`1010` with sparse digits) and its seam with the counter, where
ports appear. Random starts that are doublers and digits settle into the round shape within two rounds and then never
halted (1,477 runs of 40 rounds); the few halts were all in the first two rounds from shapes the run never has.

## Fifth round (27 December 2026): the shape of the round words

`py/shape.py` checks, for rounds 10 to 1,499, that every word splits into blocks `1+0*` of five kinds only:
x = `10`, y = `100`, u = `110`, v = `1100`, z = `1000`, with 19 allowed neighbour pairs (never vu, vv, vz, zu,
zv, zz) and never the triples uxu, uxv, uxz, vyu, vyv, vyz, zyu, zyv, zyz. Each word ends in a single `1`, and
every round's call reaches it: between 19 and 30 calls arrive there, so the whole word is rewritten each round
and grows by about 17 cells. Read as the call reads it, a word is a zone of doublers `1010` with a few digits and
exactly one defect (a single extra cell), followed by pure base-3/2 digits `100`/`010`/`110`. A `010` that a call
enters acts as the absorber and becomes `110`, which agrees with the digit cycle, so the digit zone is a pure gear
chain.

`python3 py/shape.py random 20000` gives random words of the grammar up to 3,000 calls: no call halts, and whenever
the calls reach the end the output keeps the grammar (10,601 of 10,601). The grammar breaks only where the calls die
inside the word (3,476 of 9,399 such cases), which never happens in the run. So a proof can be split in two:
(a) the grammar is kept whenever every letter receives at least one call, a finite-state statement about the letters;
(b) every round's call reaches the end, a budget argument on the counts (as for busycoq's Long49b).

## Fourth round (27 December 2026): the round frame and the letters in Lean

`lean/Rounds.lean` proves the round frame: after 14 steps the tape is `0^inf 10101 F> 0^inf`; `Call w w'` says a
call from `F` with `01` on its left turns `w` into `w'` and comes back in `A` leaving `00`, for every tape further
left; and a returned call plus 25 steps is the next round with `10 w'`. `not_halts_of_rounds`: if every round's call
returns, the machine never halts.

`lean/Letters.lean` (written by `py/letters.py`) proves one call on 11 letters for every word `X` behind them:
the doubler `1010` (two calls on `X`), the absorber `0 -> 1`, the digit `100 -> 010 -> 110 -> 100` (1, 0, 1 calls), and
the ports `1011(011)^m 010` and `1011(011)^m 0010` for m = 0, 1, 2. `lean/Gears.lean` takes any number of calls at
once: k calls on `1010 X` pass 2k to `X` (`calls_D`), and k calls on a digit move it k phases and pass 2 for every 3
(`calls_digit`, `turn`). All kernel, standard axioms.

Still missing: the ports for every m, the halting letters as lemmas, and a `Good` condition on round words that
survives a round. The bigram grammar of the letters seen in the run is not enough: random words that obey it reach
halting letters, so the condition needs counts.

## Third round (14 December 2026): the round map, and an exact simulator to 10^4809 steps

**The run is one call stack, renewed each round.** At the start of every round the tape is
`0^inf 1 0 1 0 1 F> w_k 0^inf` (first at step 14, with `w_0` empty). A *call* starts in `F` with `01` on its left
and ends when the head steps left of those two cells, in `A`, with `00` there. 25 steps later the next round
starts, two cells further left, with

    w_{k+1} = 10 · Phi(w_k),        Phi(w) = the word after one call on w.

This is exactly the frame of busycoq's `SOC_Long49b.v` (module `SOC20`: "a full round inserts 10 before a single
service"; its lemma `by_rounds` reduces non-halting to a `Good` predicate preserved by `run 1 (bp *> r)`, with
`bp = [1;0]`). The hub is the one the 13 December gear screen found (`F01 -> A00`, 79% of calls parse).
Checked against a plain simulation: all 21 rounds up to step 1.37·10^10 agree in word and start step.

**Letters.** A call on a word is computed letter by letter (busycoq's `segRLs` with the hub `(F, <01)` /
`(A, 00)`): one call on a letter `l` followed by anything turns `l` into `l'` and passes `j` calls on.

| letter | one call | role |
|---|---|---|
| `1010` | `1010`, passes 2 | doubler (Long49's `t`) |
| `100` -> `010` -> `110` -> `100` | passes 1, 0, 1 | radix-3 digit passing 2 calls per turn: **base 3/2** |
| `0` | `1`, passes 0 | absorber: takes one call and joins the next block |
| `1011(011)^m 010` | `1010 110 (010)^m`, passes 1 | port (a carry through m digits in phase `110`) |
| `1011(011)^m 0010` | passes 4 (m = 0) or 2 | port |
| `111(011)^m 010`, `1110(110)^m 010` | passes 1, 2 | ports opened when an absorber meets `110` |

A call halts only at the halting letters `1111`, `10111`, and a port followed by `111` or `0111`
(`1110111`, `10110111`, `11100111`, `101100111`, ...). Round words never contained `111` in the first 1,000 rounds; it appears only inside a
call, when an absorber `0` takes a call in front of `110`.

**The tape at round 1000** (18,227 cells): about 7,300 cells of doublers in long runs of `10`, separated by single
`0`s, then about 10,000 cells of base-3/2 digits. Read as runs of `10`, the front is
`5 . 1660 . 164 . 65 . 27 . 446 . 907 . ...`: the first run stays at 5, and some separators move right by one
`10` per round (run 2 grows 1460, 1560, 1660, 1760 at rounds 800 to 1100 while run 3 shrinks 364, 264, 164, 64)
while others stay put, so the doubler zone is a particle system of moving and fixed separators. The front gains
about 2 doublers per round, so each round sends about 4 times as many calls into the digits, and the digit zone
grows by log_{3/2} 4 ≈ 3.4 digits per round. The word grows by 18.26 cells per round and each round takes about
4.0 times as many steps as the one before.

**Exact accelerated run.** `py/rounds.py` applies gear letters to any number of calls at once (closed form) and
ports one call at a time; everything else is the machine itself. 8,000 rounds take 12 minutes: **no halt in the
first 10^4809 steps** (round 8,000 ends at step 10^4809.86; the word then has 146,009 cells). Port letters stay
short: 31,420 of the 38,474 port uses are 7 cells long (mostly `1011010`), and the longest port is 32 cells (round 5,575).

**Status of a proof.** The `SOC20` frame carries over unchanged (`init`, `round`, `by_rounds`), and `1010` is
Long49's doubler. What is new is the digit (radix 3, passes 1, 0, 1, so not a `gear` in `SOC_Long49b`'s sense,
which passes only at the wrap; an affine pass count `floor((i+p+1)/3) + floor((i+p)/3)` is needed), the absorber
`0`, and port families with unbounded m. A Long49-type proof would need a `Good` predicate saying that no
absorber is ever called in front of `110` when the port it opens is followed by `0111`/`111`. Whether a price
(a weight on letters that pays for every port) exists is open; the near-miss record is in the halting odds.

Scripts: `python3 py/rounds.py check` (rounds 0 to 14 against a plain simulation, 13 s),
`python3 py/rounds.py run 1000 100`.

## Scripts

`py/rules.py` writes `lean/Rules.lean`; `py/letters.py` writes `lean/Letters.lean`; `py/shape.py` checks the shape of the round words; `py/counter.py` reads the digit zone as a counter; `py/defect.py` checks the defect rules; `py/portgen.py` writes `lean/PortsGen.lean`; `py/shapeall.py` checks the hypothesis of the conditional theorem. C tools of the batch: `../1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/c/`.


## First look

Growth class **exp/exp** (left: exp, exponent 0.051; right: exp,
exponent 0.062). After 1,000,000,000 steps: 271 cells visited (33 left of the
start, 223 right), 118 ones.

- left, step 899,271,976: `A>0 0^3 1 0 1 0 1 0 1 0 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0^2 1 0 1 0 1 0 1 0^2 1 0 1 0 1 0^2 1 0 1 0 1^2 0 1^2 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1 0^2 1 0 1 0^2 1 0 1 0 1^2 0 `
- right, step 901,878,298: `1 0 1 0^3 1 0^3 1^2 0 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1^2 0 1 0 1 0^3 1 0 1 0 1 0^3 1 0 1^2 0 1 0 1 0^3 1 0 1 0 1 0 1^2 0^3 1 0 1 0 1 0 1^2 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1^2 0 1 0 1^2 0 1 0^3 1 0 1^2 0 1 0 1 0 1^2 0 1 0 1 0 1^2 0 1 0 1 0 1^2 0^3 1^2 0 1 0 `
- right, step 990,380,713: `1 0 1 0^3 1 0^3 1^2 0 1 0^3 1 0^3 1 0 1 0 1 0 1 0 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0^3 1 0^3 1 0 1 0 1 0 1^2 0^3 1 0 1 0 1 0 1 0 1 0^3 1^2 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1^2 0 1 0 1^2 0 1 0 1 0 1^2 0^3 1^2 0 1 0^3 1^2 0 1 0^3 1 0 1^2 0^3 1 0 1^2 0 1 0 1 0 1^2 `

## Pages

- [`pages/holdouts/1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD/explainer.html`](../../pages/holdouts/1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD/explainer.html)
- [`pages/holdouts/1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD/proof-status.html`](../../pages/holdouts/1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD/lean/check.sh
holdouts/1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD/lean/check_long.sh   # no halt in 10^10000 steps, compiled code, 4 min
```
