# 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA

bbchallenge id 157503. A six-state holdout of BB(6), third of the family of six starting `1RB0RB` (holdout indices
31–36). **Open.** The tape is a row of blocks of 1s separated by single 0s; every excursion sends a left-going pass
from the right end that shifts blocks one cell right until it meets a block of length 1. The machine can halt only
if a pass reaches the *leftmost* block while that block has length 1. The passes reach deeper and deeper like a
counter. The blocks are digits and one excursion is a simple exact map on them, proved in Lean; it shows that the next
new leftmost cell after step 29,281 comes only at about step 10^20, with no halt before it. The machine probably halts,
but at a time far out of reach.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RB |
| B | 1LC | 1RA |
| C | 0LF | 0LD |
| D | 1LE | 1RB |
| E | 1RA | 1LC |
| F | --- | 1LA |

Relatives: machines 31 (`1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA`) and 32 (`1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC`)
share `A = 1RB 0RB` and `B1 = 1RA` (the right sweep flips `11 ↔ 01`) and the same plan — a pass from the right end
that stops at a block of a certain kind, and a halt only when that block is the leftmost one — but they are different
machines (not equal up to mirror image and renaming of states), and the stopping block differs: odd blocks for 31,
blocks of length 3n+3 for 32, blocks of length 1 here.

## What it does

**Where it can halt** (a hand argument from the table, with the Lean runs as the pieces). The only halting
transition is F on 0. F is entered only from C on 0, and C from B on 0 or E on 1, so a halt is `0 A> 1 0`
(`halt_a`) or `0 0 E> 1` (`halt_e`). The first never occurs after the start: A is entered from B or E moving
right, which write a 1 behind it, or from F moving left, which writes a 1 in front of it. E is entered only from D
on 0 moving left, so a halt is exactly `0 0 1 D> 0`: D on a separator with a block of length 1 left of it, and two
0s left of that. Inside the tape the 0s are single (proved at every excursion start for as long as the digit
map below applies, `next_run`), so this means: **the leftmost block has length 1 and a pass
reaches it.**

**The pass** (`lean/Rules.lean`, all values, any surrounding tape). From the right end the head runs left through
the last block in states C, B, D at three steps a cell (`c_run`). At each separator it looks at the block to the
left:

| block left of the separator | what happens | theorem |
|---|---|---|
| length ≥ 2 | the block is shifted one cell right and the pass goes on | `c_shift` |
| length 1, not leftmost | the block becomes `1 1` and F turns the head around | `c_stop` |
| length 1, leftmost | F reads 0: **halt** | `c_halt` |
| the leftmost block, length ≥ 2 | the head turns right and the tape grows on the left (a *left record*) | `c_lead` |

Then the head returns right flipping pairs (`sweep_d`, `sweep_b`) and the right end grows by about one cell per
excursion (√steps growth).

**The counter.** The last left record that a simulation has met is at step 29,281. At step 29,479 (`counter_start`,
`lean/Start.lean`, `native_decide`) the tape is

    Q (110101)^26 1 1 A> 1,     Q = 1^4 0 1 0 1 0 1 0 1^3 0 1^3 0 1^3 0 1^3 0 1 0 1 0 1^3 0 1 0 1 0 1 (40 cells)

so the 26 copies of `110101` (blocks `1 1`, `1`, `1`, …) sit between the fixed prefix and the right end. Passes stop
at the first singleton block from the right; the depth of the passes follows a ruler-like pattern (period 6 at the
bottom: depths 196, 194, 192, 196, 194, then a deeper one), like a counter in a mixed radix. The deepest pass so
far moves left in steps of 2 to 12 cells, each new depth taking several times as many excursions as the last
(macro simulator, mode 1):

| depth (cells from the left end) | right-end records (2 cells each) | step |
|---|---|---|
| 162 | 780 | 1.9·10^6 |
| 136 | 1,848 | 1.2·10^7 |
| 122 | 5,028 | 9.8·10^7 |
| 110 | 10,788 | 4.6·10^8 |
| 98 | 41,016 | 6.7·10^9 |
| 88 | 171,852 | 1.2·10^11 |
| 86 | 184,332 | 1.36·10^11 |

None deeper by 1.36·10^11 steps (where the run was stopped). The leftmost block is now `1^4`; a left record (`c_lead`) can change it, and so can a
pass that turns at the second block (the return sweep rewrites the end of the leftmost block), so nothing simple
keeps it from becoming a singleton.

**Small counters.** Starting the machine on `Q (110101)^m 1 1 0` in state B (the configuration one step after
`counter_start`, with m copies) the next left record comes, without a halt, for m = 0 … 9 and 11, after 22, 28, 274,
112, 1,456, 496, 12,784, 14,536, 12,784, 4,936 and 10,696 right-end records: growing fast but irregularly in m; we
found no closed law like that of machine 31.

**The leftmost block, by parity** (5 December; exact simulation, not yet Lean). Write a for the length of the
leftmost block. A left record (`c_lead`) always leaves a = 4 with a singleton second block (`1^4 0 1 0 1^3 0 …`). A
pass that stops at a singleton second block (`c_stop`) changes a as follows, whatever lies further right:

| a before | after the pass and its return sweep |
|---|---|
| a ≥ 3 | a − 2, the second block still a singleton |
| 2 | 1, the second block now `1^3` |
| 1 | 2, with a new leftmost cell (a left record that is not a `c_lead`) |

So a keeps its parity except at a = 2 → 1 and 1 → 2, and a halt (`c_halt`) needs a = 1 when a pass gets past the
second block. Started on `Q (110101)^0 1 1 A> 1` the run shows the whole path: a = 4 after the first left record
(step 2,565), 4 → 2 at step 491,342,914, 2 → 1 at step 1,509,029,586 (second block `1^3`, so the next pass that
crosses it would halt), then the third block is rewritten, the second becomes a singleton again, and a 1 → 2 left
record follows at 4.79·10^10 steps; at 8.91·10^10 steps a `c_lead` left record sets a = 4 again (macro simulator
`c/mrun.c`; exact simulation agrees up to 3.6·10^10 steps). No halt on the way. Parity alone is therefore not an invariant: the lead's mod-2 lattice is real, but
the 2 → 1 step crosses it.

**No closed set of run residues.** The generic decider `rwlcps` (project files `closedsets/`: runs of 1, 2, 3 or 6
cells, counts exact below 2 or 3 and otherwise kept mod 1, 3 or 6, windows of 2 to 6 runs per side, both pair
alignments; 288 settings) finds no closed set: every setting reaches a halt in the abstraction or its configuration
limit.

**The digit map** (25 December, `lean/Digits.lean`). This is the block-word macro step. When the head stands on the blank
right of the tape in state B, the tape is `1^a 0 1^(2 d1+1) 0 … 0 1^(2 dn+1) 0 1 1`. Write it as the leftmost length `a`
and the digits `d1 … dn`. One excursion looks for the rightmost digit 0; let `Y` be the digits right of it (none is 0).

| word | next word |
|---|---|
| `… X 0 Y`, X ≥ 1 | `… X−1 0 G(Y)` |
| `… P 0 0 Y` | `… P+1 G(Y)` |
| `a`, `0 0 Y` | `a+2`, `G(Y)` |
| `a`, `0 Y` | a ≥ 3: `a−2`, `0 G(Y)`; a = 2: `1`, `G(Y)`; a = 1: `2`, `G(Y)` |
| `1`, `Y` | **halt** |
| `a ≥ 2`, `Y` | a left record (below) |

`G(Y)` reads `Y` from the left with an open digit c = 1. A digit 1 adds 2 to c. A digit b ≥ 2 writes c, then b − 2 zeros,
and opens a new digit c = 2. The open digit is written at the end. So a row of 2s at the right end stays a row of 2s, one
longer, and only the short part left of it matters.

A left record with an odd leftmost block keeps the word short. With an even one (a and `Y` with last digit 2) the new
word is `4`, `0^(a/2−1)` followed by `1 0^(b−1)` for each digit b of `Y` except the last, then `2 1 0`. The row `2^m`
becomes `(1 0)^(m−1) 2 1 0`: everything that was short becomes long.

The run from blank tape is in this form from step 29,520 on (`start`): `a = 4` and the word
`0001111 (001)^2 (01)^24 0210`. The machine halts exactly from words with a = 1 and no digit 0 as far as the map goes
(`halts_word`, `halts_of_word`). The map covers every word except a left record with an even leftmost block whose last
digit is not 2.

**How far the run goes** (`c/digits.cpp`, exact but not Lean). The next left record comes after 4,946,862,998 excursions,
when the tape is 9,893,726,196 cells long, at about 10^20 steps (the step count is about the square of the length). There
is no halt before it. At that moment a = 4 and the digits are 28 numbers from 1 to 15 followed by 1,648,954,332 digits 2.
The word after it has about 3.3 billion digits. Clearing the earlier 65-digit word took 4.9 billion excursions, and the
time grows exponentially with the length, so the next record is out of reach.

**It probably halts** (sampling, not a proof). Call the time between two left records a round. The leftmost block then goes
4 → 2 → 1 or back up, and the round ends with a halt if the last value is 1. `py/digit_map.py rounds` starts rounds from
words of the right shape, cut to a few dozen digits: of 250 such rounds 105 ended in a halt, 143 in a left record, and 2 did not finish. The first digits of the real next word, cut in the same way,
halted in 54 of 98 finished samples. If the real rounds behave like these, each has a fixed chance to halt and the machine
halts sooner or later, but only after a number of steps that is exponential in 3 billion or far more. No rule we know
forbids it: the word `0 (10)^4 210` with a = 4, of the same shape as the real one, halts after 326 excursions
(`bad_halts`).

**Three moves** (27 December, `c/outcomes.cpp`). The digits can also be read as a list of pairs of cells, nearest first: a digit d is d pairs `1` and then a pair
`0`. Three moves a, c and d act on such a list. Each changes the first pair and sends a list of moves on to the pair behind it:

| move | first pair 0 | first pair 1 |
|---|---|---|
| a | becomes 1 | becomes 0 |
| d | stays 0, sends c | stays 1 |
| c | becomes 1, sends a | becomes 0, sends d, then c |

One excursion puts a pair 1 in front and does c on the rest. At the left end the rest x of the leftmost block is 0 or 1: a flips it, d at x = 0 adds a pair 0, **c at
x = 0 halts**, and c at x = 1 is a left record. So a round `u (1 0)^k 2 1 0` ends when the first c arrives at the left end, and the parity of the a's that arrived before
decides between a halt and a record. The row of 2s at the right end sends the fixed stream c a d c d c a, over and over, into `u (1 0)^k`.

This was meant to predict the next real round (k = 1,648,954,331) without running it. It does not. Simplified with all relations between short lists of moves (up to 7
moves, such as a a = nothing and d a d a = a d a d), the stream that comes out behind k pairs `1 0` still gets about 1.4 times longer with every pair. The ends of the rounds, with a = 4 and k = 0, 1, 2, … (H halt, R record):

| u | ends |
|---|---|
| 0 | HRRRHRRRHRHRRRHRHRRRHRRRHRRR |
| 01 | RHHRHRHHHHHRHRRHHHHRRRHRRHRRHH |
| 03 | RHRHRRRRRHHHRRRHHRHRRRRRRRHHH |
| 02 | HRHRHRHHRRHRHHHRHHRRHRHHH |
| 012 | RHRHHHRRHRRRRRRRRRRRRHRR |
| 0100 | HRHRHRRRHRHRHRRRHRHHHRRRH |

For u = 0 no odd k halts, up to k = 27. For the other u we see no pattern. All values up to k = 7 were compared with `step` of `py/digit_map.py` and agree. So the
outcome of the next real round stays unknown.

    g++ -O2 -std=c++17 -o outcomes c/outcomes.cpp
    ./outcomes 0 4 20 3e9

**The rule backwards, and words that never halt** (26 December, `lean/Reverse.lean`, `py/reverse.py`). The map can be undone.
Forwards it acts at the last digit 0; backwards it acts at the last *odd* digit c: the digits right of c tell what `Y` was,
and `X−1 0 G(Y)` or `P+1 G(Y)` tells which case it was. So no two words with a digit 0 have the same next word
(`prev_next`, `next_inj`). A row of 2s at the right end only gets longer and changes nothing else (`next_tail`), so words
are compared here up to that row. Within a round there are then three cases:

* The round comes back to its own first word. Then it repeats and the machine **never halts** (`not_halts_of_loop`).
  Such words exist: every tape whose word ends in `1 0 1 0 3` is back after 12 excursions, whatever stands left of it
  (`never_halts`).
* The round ends at a word without a digit 0: a halt or a left record. Followed backwards from its first word it may also
  reach a word with only even digits, where no earlier word exists. A word on such a path is not in a repeating round.
* The round goes on for ever without repeating. No example is known: all 4,888 words with only even digits that were tried
  (a = 1 to 4, up to 8 digits) end, 1,227 in a halt and 3,661 in a record.

A round that does not start in a repeating cycle can never fall into one, because the map can be undone. Rounds that start
like the real ones, from `0 u (10)^m 210` with a = 4, were sorted for random short u: with m = 0, 86 of 400 repeat, with
m = 1, 3 of 400, and with m = 2 to 5 none of 1,600. The next real round has m = 1,648,954,331, so a repeating round is
possible but looks very unlikely. Known periods are 12, 96, 768, 1,536 and 6,144, all of the form 12·2^k.

## Status

Open, probably halting. Proved: the pass and its four endings, and one excursion as a map on digit words (kernel); the
start of the run as such a word (native). Computed with the map: no halt up to the next left record, about 10^20 steps.
Not proved: whether a round ever ends with a leftmost block of length 1. It would also be enough to find a round that repeats;
then the machine never halts. Samples say that this is much less likely.

## What is proved

| result | level | where |
|---|---|---|
| halts exactly when F reads 0 | kernel | `step_none_iff`, `lean/Blank.lean` |
| no halt in 10^4 / 10^7 steps | kernel / native | `blank_runs_kernel`, `blank_runs_native` |
| the halting patterns `0 0 E> 1`, `0 A> 1 0` | kernel | `halt_e`, `halt_a`, `lean/Rules.lean` |
| the pass and how it ends (shift, stop, halt, left record), all values, any context | kernel | `c_run`, `c_shift`, `c_stop`, `c_halt`, `c_lead`; generated by `py/gen_rules.py` |
| the right sweeps | kernel | `sweep_d`, `sweep_b` |
| step 29,479 is `Q (110101)^26 1 1 A> 1` | native | `counter_start`, `lean/Start.lean` |
| one excursion as a map on digit words, for every word; any number of excursions | kernel | `next_run`, `iter_run`, `lean/Digits.lean` |
| a word with a = 1 and no digit 0 halts; `0 (10)^4 210` reaches one | kernel | `halts_word`, `bad_halts` |
| the map can be undone, so no two words with a digit 0 have the same next word | kernel | `prev_next`, `next_inj`, `lean/Reverse.lean` |
| the machine never halts from a word ending in `1 0 1 0 3`, whatever is left of it | kernel | `never_halts`, `not_halts_of_loop` |
| step 29,520 is the word `0001111 (001)^2 (01)^24 0210`, a = 4; it halts if the map leads to such a word | native | `start`, `halts_of_word` |
| no halt before the next left record, about 10^20 steps | trusted | `c/digits.cpp` |
| no halt in 1.36·10^11 steps; depth records above; small-counter epochs | trusted | `c/mrun.c` (`./mrun <M> 2 <steps> 1`) |

## For later

* Predict the outcome of a round from the word `u (1 0)^m 2 1 0` without running it. For `0 (1 0)^k 2 1 0` with a = 4 the
  round ends with an odd leftmost block for even k and an even one for odd k, for every k from 3 to 14. With other digits
  in front the pattern is not this simple.
* Prove that every round ends or repeats, for example by a bound on the length of the words in a round.
* If a rule for the outcome exists, the next round (m = 1,648,954,331) could be settled even though it cannot be run.

## Check

```sh
python3 holdouts/1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA/py/digit_map.py          # the map against the machine
python3 holdouts/1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA/py/reverse.py            # the map backwards, and which rounds repeat
g++ -O3 -march=native -o digits holdouts/1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA/c/digits.cpp && ./digits      # about a minute
. /etc/profile.d/lean.sh && holdouts/1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA/lean/check.sh
gcc -O2 -o mrun holdouts/1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA/c/mrun.c && ./mrun 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA 2 1e12 1
```

## Pages

- [`pages/holdouts/1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA/explainer.html`](../../pages/holdouts/1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA/explainer.html)
- [`pages/holdouts/1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA/proof-status.html`](../../pages/holdouts/1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA/proof-status.html)
