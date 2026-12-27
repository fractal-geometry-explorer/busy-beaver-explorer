# 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE

bbchallenge id 38519. One of the six-state holdouts whose halting from blank tape is open. Its run is a
**Collatz-like 3/2 map on one counter, driving a slowly growing stack on the right**; the macro rule is found and
proved in Lean for every tail, halting is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1LC | 1RD |
| C | 1LA | 1LC |
| D | 1RA | 0RE |
| E | 1RD | 1LA |
| F | --- | 0LE |


## What it does

Notation: `1^n` is n ones, `0^g` is g zeros, `A>` is the head in state A on the next cell. The right end of the
tape never moves after the first few thousand steps; everything happens at the growing left end.

**Epochs.** The run passes through configurations

    E(g, R) = 0^inf A> 0 1 0^g R

(the head just left of the tape, a single 1, a gap of g zeros, the rest R of the tape): E(8, `1^4`), E(18, ...),
E(24, ...), ... with g = 18, 24, 30, 42, 60, 84, 120, 174, 258, 378, 564, 840, 1254, 1878, 2808, 4206, 6306, 9450,
14172, 21252, 31872, 47802, ... (all multiples of 6 from 18 on).

**Inside an epoch: sweeps.** From E(g, R) the machine writes `1^12 000 1111` at the left end and enters

    X(n, m) = 0^inf A> 0 1^n 000 1111 0^m R      (first X(12, g-11))

and one sweep (the head runs right to the marker and back) is

    X(n, m+4) -> X(n+6, m)    in 3n+44 steps         (lean/Rules.lean `xstep`, lean/Phase.lean `sweep`)

so the block of ones grows by 6 while the marker 1111 eats 4 zeros of the gap; `sweeps` in Phase.lean iterates it
(j sweeps, j(3n+44) + 9j(j-1) steps). When fewer than 4 zeros are left (3 if g = 2 mod 4, 1 if g = 0 mod 4), the
marker hits R, the front of R is rewritten, the block of about 3g/2 ones is turned back into a gap, and the next
epoch starts.

**The epoch map.**

    E(g, R) -> E(3g/2 + c, R'),   (c, R') = T(g mod 4, R),   c in {-9, -6, -3, +6}

T depends on g only through g mod 4 (checked for g, g+4, g+8, g+12 for each R tried, and epoch by epoch along the
real run: `python3 py/epochs.py direct 30`, all 28 epochs past g = 100 agree). Examples:

    g = 2 mod 4, R = 1^11 0^8 1^4 0^16 S  ->  c = -3, R' = 1^23 0^2 1^4 0^16 S
    g = 0 mod 4, R = 1^11 0^8 1^4 0^16 S  ->  c = -6, R' = 1^11 0^8 1^4 0^4 1^4 0^16 S

So the counter g follows a Collatz-like map g -> 3g/2 + c (like Antihydra's 3/2 map), and its residues mod 4
(essentially the binary digits of g/2, read one per epoch) are fed into R. R is a list of runs (mostly `1^4`,
`1^8` separated by even gaps) that behaves like a stack: each epoch rewrites only its first few runs, pushing or
popping a little; the deep part of R is untouched for long times (the last 9 runs `1^4 0^12 1^4 0^18 1^8 0^28 1^4
0^2 1^4` have been fixed since 10^7 steps).

## Where it could halt

The machine halts only on F reading 0 (A reads a 1 and the next cell is 0). In random searches over short R
(`py/epochs.py`, function `epoch`) halts come only from R containing a lone `1` run; the R that occur have runs of
ones of length 2, 4, 6, 8, 11, 17, 23, ... Since R only changes at its front, a halt needs the front to eat its way
down into R far enough to produce such a configuration.

## Evidence

- The class map T, iterated with g as an exact integer (`python3 py/epochs.py abstract 300`): 300 epochs past
  g = 4206, up to g of about 10^55 (around 10^110 machine steps), with no halt. R grows steadily, from 13 runs
  to about 190 (about 0.6 runs per epoch); with random residues instead of the real ones it grows at the same rate.
- Direct simulation agrees with the macro rule epoch by epoch up to 3·10^11 steps.

Tape samples (runs of 1s separated by single 0s, left to right; `a^k` is k runs of length a; a long middle is cut with `...`):

- step 10,000,000: `2702 16 0^2 4 0^2390 11 0^7 4 0^23 4 0^11 4 0^17 8 0^27 4 0 4`
- step 100,000,000: `6006 6 4 0^10160 23 0^21 4 0^19 4 0^11 4 0^17 8 0^27 4 0 4`
- step 1,000,000,000: `44842 1688 0^2 4 0^848 11 0^7 4 0^15 4 0^17 4 0^19 4 0^11 4 0^17 8 0^27 4 0 4`

## The epoch map, proved, and the twin machine (27 December 2026)

**The map.** `lean/EpochMap.lean` proves the epoch map for every gap g >= 24 and every tail R (`phase_spec`, kernel).
Once the marker has eaten the gap, the left part of the tape is one block of ones that is only ever crossed as a whole
or erased as a whole, so an epoch end is a run of the machine on two finite words, and g enters only through g mod 4.
No measured table is left in it. From this:

* `halts_iff` (kernel): the machine halts from blank tape if and only if the orbit of the map from g = 24, R = `1^21`
  (step 907) halts.
* `no_halt_long` (`native_decide`, `lean/check_long.sh`, 3 minutes, 7 GB): 2^25 = 33,554,432 epochs without a halt, so
  **no halt in the first 10^11,817,000 steps**. Before: 10^4,100 in Lean, 10^110,443 by an unproved simulator.
* **No halt in the first 10^1430 steps by Lean's kernel alone (27 December 2026).** The kernel runs 4,096 phases of the map, in 16 parts by halving. About 2 minutes, 4 GB. (`long_run`, `lean/LongKernel.lean`)

**The twin.** Rename the states of [`1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`](../1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD/README.md) by A→D, B→A, C→B, D→C.
The two tables then differ in two entries, A1 (`1RF` here, `0RF` there) and F1 (`0LE` here, `0LC` there). F is entered
only from A reading 1, and the three steps from there do the same in both machines. So from every tape and every state
but F, one halts if and only if the other does (`halts_iff_twin`, `lean/Twin.lean`, kernel): this holdout is that
machine started on blank tape in its state B, and that one is this machine started in state D.

**In step.** From gap 840 on (step 351,671 there) the two runs have the same gaps and the same tails but for the
bottom:

    gap 840, tail 1^11 0^20 1^4 0^18 1^8 then 0^28 1^4 0^2 1^4 (this machine) or 0^10 1^8 (the twin)

`in_step_long` (`native_decide`) proves that 2^23 = 8,388,608 epochs later the gaps are still equal and the tails
differ only in those last 36 and 18 cells. The tail is a stack that grows on average (measured over 2,000 epochs: from
epoch 100 on the head never came within 590 cells of the end, from epoch 1,000 on never within 6,200), so the runs can only part if it is one
day worn down to its bottom. That the two holdouts have the same answer is therefore very likely, but not proved.

## Free residues: a halting word exists (26 November 2026)

The shortest residue sequence asked for under "Next steps" was searched with
`holdouts/1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD/py/freehalt.py` (that machine has the same epoch structure, and the same tails
occur along the word below; the script serves both). With g mod 4 chosen freely at every epoch:

- No halt and no lone run `1` in R within 17 epochs of the first R (`1^4`), all choices tried.
- A halt is reachable in 172 epochs. A lone 1 is made by wearing down the odd run of `11 .3 4` at the bottom of R
  (`.n` is a gap of n zeros): 11, 9, 7, 5, 3, 1, each step needing a longer stretch of epochs with g = 2 mod 4 (4, 5,
  11, 23, 47 in a row). Then 70 epochs with g = 0 mod 4 use up the gap above the lone 1 and the second epoch
  after them with g = 2 mod 4 halts:

      0000 2 0 2222 0 22222 0 2^11 0 2^23 0 2^47   ->   11 .3 4 .567 1 .3 4   (after 100 epochs)
      0^70                                         ->   851 .3 4 .7 1 .3 4    (after 170 epochs)
      2                                            ->   867 .4 1 .3 4         (after 171 epochs)
      2                                            ->   halt

- The last six epochs were also run with real gaps: `0^inf A> 0 1 0^96 R` with R = `803 .3 4 .39 1 .3 4` halts in
  its sixth epoch.

The residue of the next gap is one more binary digit of g, so every finite word of residues is followed by some
gap. A proof of non-halting therefore cannot treat the residues as free (the method of DeepMind's cryptids pull
request 37, which works for any tail, does not apply): it has to show that the orbit of g -> 3g/2 + c never spells
such a word, about 170 chosen residues in a row. Heuristically one given word has probability about 2^-170 per epoch.

## What a halt needs: the word `010` (27 December 2026)

**Proved** (Lean, kernel only, `halt_needs_word` in `lean/NeedsWord.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`).
Look at the tape whenever the head is at the left end: state C on a 0, blank tape beyond. If the run from blank tape halts,
then at its last such visit the word `010` stands on the tape, read from the head to the right. From any
tape without the word, whether the run makes it or not, the machine comes back to the left end before it can halt.
The certificate has 797 local situations.

**Computed** (`tools/foursweep/word_run.cpp`). In the first 10^10 steps the word is on the tape at none of the 76,904 visits.
Written into the tape at such a visit, at a random place, the word leads to a halt before the next visit in 232 of 990 trials.
So the word is dangerous, and a proof that this machine never halts can aim at one statement: the run never builds it.

## Status

Open. Proved in Lean: the halting configurations, no halt in 10^7 steps (`lean/Blank.lean`), the sweep rule and its
iteration (`lean/Rules.lean`, generated by `py/rules.py` with `bbtools.symtm`, and `lean/Phase.lean`), and since
27 December the epoch map itself, with "halts if and only if its orbit halts" (section above). Computed first in
Python: the epoch map, its independence of g within a class mod 4, and 300 epochs of it without a
halt. Heuristic: the stack R grows linearly in the number of epochs, so the chance that its front ever reaches deep
enough to halt drops with every epoch; like Antihydra, a proof would need control of the residues of a 3/2 map.

### Next steps

- Done (27 December): the epoch map in Lean for every R. Open: describe R as a stack automaton exactly, its alphabet
  and push/pop rules.
- Done (26 November): a residue sequence that leads to a halt, see "Free residues" above. It is the shortest the
  guided search found (172 epochs from the first R, 180 from a later R of the sibling), not a proved minimum.

## Remainder classes (family survey)

- **Rounds between end events, by remainder class** (trusted). Sample the run whenever the head is in state A reading 1 with only 0s to its left. Read rightwards from the head, the tape is then `A U^m B`: one long periodic block between two short context words. For each class (A, U, B, m modulo 1 or 4 (the smallest modulus that works for the context)) the next sample is simulated for six values of m and extended as an affine map of m (with a cubic step count). Along the direct run from blank tape to 3·10^9 steps (48 events) the class map predicts the next event in all 22 rounds it applies to. This is an extrapolation checked by computation, not a proof. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE L A 1 check 3e9`
- **960 rounds of the class map without a halt** (heuristic). Iterated with exact integers from the event at step 352,750 of the run (A = `11`, U = `0`, m = 839, B = `1^11 0^20 1^4 0^18 1^8 0^28 1^4 00 1^4`): 960 rounds without meeting a halting class; m then has 291 bits (about 10^174 steps of the machine). 960 distinct contexts occur, the longest of 3,098 cells. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE L A 1 orbit 960`
- **No halting class among 5,000 contexts** (heuristic). Breadth first from the starting context, with every remainder at every context (whether or not the numbers can really produce that sequence of remainders, and only for m large compared with the contexts): 5,000 contexts expanded, 8,184 found, to depth 14. None of them halts; the search is not complete (the set of contexts keeps growing), and it says nothing about a halt that needs a context as long as the block itself. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE L A 1 bfs 5000`

## Pages

- [`pages/holdouts/1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE/explainer.html`](../../pages/holdouts/1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE/explainer.html)
- [`pages/holdouts/1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE/proof-status.html`](../../pages/holdouts/1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE/proof-status.html)

## Check

```sh
python3 holdouts/1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD/py/freehalt.py check
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE/lean/check.sh
holdouts/1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE/lean/check_long.sh      # 3 minutes, 7 GB
```
