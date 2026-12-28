# 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---

bbchallenge id 159355. One of the six-state holdouts. **A base-4 counter of walls in a sea of `100`**, incremented
from the right end; walls drift, merge and are born. Analyzed by hand (group G02, two passes): the sample-to-sample
rules are worked out exactly and the main ones, including the overflow, are proved in Lean for carry chains of any
length. Whether it halts is still open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LA |
| B | 0LC | 0RE |
| C | 1LD | 1LB |
| D | 1RE | 1LF |
| E | 1RC | 0RA |
| F | 0RC | --- |

## What it does

**Sample point**: C on a 0 at the right end of the tape (not the left end, as in the first pass). There the tape is

    0^inf  (100)^r1 W1  (100)^r2 W2  ...  (100)^rk Wk  (100)^last  1 0 1 C>0  0^inf

a list of *digits* `(100)^r W` (a run of r words `100`, then a wall W), then the last run. The walls:

| wall | cells | role |
|---|---|---|
| S0 | `1000` | digit 0 |
| S1 | `110` | digit 1 |
| S2 | `10000` | digit 2 |
| S3 | `1010` | digit 3 |
| S | `10` | the `10` at the left end, and the left wall of some mergers |

Example (step 1,999,995,206): `[0]S [14]S1 [490]S0 [922]S1 [1642]S0 [427]S0 [5933]S2 [15297]S0 [4360]`.

**One sweep = add one.** From the right end the head walks left across the *carry chain* (the S3 digits next to
the end), changes the first other digit (the *stop*) and walks back, turning every S3 of the chain into S0; the
last run grows by one. The head goes no further left than the stop. In digit form (`lean/Sweeps.lean`, any chain
length, runs unchanged unless shown):

| rule | stop before | stop after |
|---|---|---|
| `sweep_s0` | `[a+1]S0` | `[a+1]S1` |
| `sweep_s1` | `[a+1]S1` | `[a]S2` |
| `sweep_s2` | `[a+1]S2` | `[a+1]S3` |

So each digit cycles S0 → S1 → S2 → S3 → S0 (with a carry): a base-4 counter, lowest digit next to the head. **A
digit's left run shrinks by 1 per cycle** (at its S1→S2 step) and nothing else changes it; the last run grows by
one per sweep (the √t side). The first pass's observation — at each visit of the left end block i has lost 4^(i−1) — is this rule seen
from the left: between two overflows the i-th digit from the left goes round its cycle 4^(i−1) times, and its
left run (block i) loses 1 each time.

**Edge events** (each a symbolic run of the machine; all starred ones are Lean theorems for any carry chain):

- *Overflow* (`overflow`\*): `0^inf 10` followed only by S3 digits: the head crosses the whole tape, every S3
  becomes S0 (runs unchanged) and a new digit S1 is born at the right end, with the old last run as its left run
  and a new last run of 1. These are the first pass's visits of the left end. Example, step 3,364,427,683:
  `[0]S [13]S0 [487]S0 [910]S0 [1595]S0 [239]S0 [5182]S0 [12291]S0 [16383]S1 [1]`.
- *Merger* (a run used up): an S1 with left run 0 receiving a carry cannot shorten it. After S = `10`
  (`merge_s_s1`\*) the two become one S0 (one digit fewer); after S3 (`merge_s3_s1`\*) they become `[a+1]S [0]S0`.
- *Other mergers*: the wall before an S1 of run 0 decides the result, cell by cell `W 110 → W 00`: after S2 it
  becomes X6 = `1000000` (`merge_s2_s1`\*), after S0 it would become X5 = `100000`, after S1 a block `11000`
  outside the vocabulary (which then turns into `1110`, `1100000`, ...). The real run only shows S, S3 and S2
  there (see the K relation in Notes). X6 as a stop becomes `[a]S0 [0]S` (`sweep_x6`\*), X5 becomes `[a+1]S`
  (`sweep_x5`\*).
- *The left end* (all Lean theorems for any carry chain): `0^inf 10 110` (S then S1 with run 0) becomes
  `0^inf 1000` (`left_s_s1`\*). With a first digit of run 0 as the stop: `[0]S0 → [0]S1` (`left_s0`\*),
  `[0]S1 [a]S3... → [a]S0...` (it vanishes, `left_s1`\*), `[0]S2 → [0]S3` (`left_s2`\*), `[0]S3` with only S3
  after it `→ [0]S [0]S0` (`left_s3`\*); `[0]S [0]S0 → [0]S [0]S1` (`left_s_s0`\*), `[0]S [0]S2 → [0]S3 [0]S`
  (`left_s_s2`\*), and `[0]S3 [0]S` followed by S3 digits overflows to `[0]S [0]S0 ...` with a new S1 at the right
  end (`left_s3_s`\*). None halts; all return to the digit form. An S with a run as the stop (from X5) reaches
  further left than `seqtm` allows a fixed window (`TouchContext`); not in Lean.

**Halting**: F reading a 1 is the only halt. None of the rules above passes through it.

## Status

Open. The digit model is exact (checked against the direct run) and it ran to 2.2·10^15 steps without a halt or
an unknown event; every edge event seen is a Lean rule for any carry chain, but no closed set of configurations
has been found (Notes for later). Every birth and merger sets the K and drift Δ of its new neighbour pairs by a
fixed rule (`lean/Events.lean`, 9 December), and by the merger table it can only halt at a merger after an S1 whose right
neighbour is nearly used up: in the exact run to 1.49·10^90 steps the closest such approach (Δ = 74,718 against the
needed 2, 6 or 10) was near 10^15 steps.

- **Lean, kernel**: `lean/Sweeps.lean` (from `py/sweeps.py`, lists by `lean/Seq.lean`): `sweep_s0`, `sweep_s1`,
  `sweep_s2`, `sweep_x5`, `sweep_x6`, `merge_s_s1`, `merge_s3_s1`, `merge_s2_s1`, `overflow`, and the eight
  left-end rules `left_s_s1`, `left_s0`, `left_s1`, `left_s2`, `left_s3`, `left_s_s0`, `left_s_s2`, `left_s3_s`:
  each one sweep for every value of the runs, **every carry chain ts (any length)** and every tape L beyond the
  stop. `lean/Rules.lean`: the eight shift rules of the first pass. `lean/Blank.lean`: no halt in 10^7 steps.
- **Trusted** (`py/digits.py`): the digit simulator — each sweep a symbolic run of the machine on a window, cached by
  its shape — agrees with the direct run at all 14,148 sample points up to 2·10^8 steps (`digits.py check 2e8`:
  tapes and step counts); from the sample at 2·10^9 steps it ran 4.9·10^7 sweeps more, to 2.2·10^15 steps: no
  halt, no unknown shape. The first block went 14 → 1 (one per overflow, 13 overflows) and was used up near
  2.1·10^15 steps: the left end went `[0]S [1]S0 ...` → `[0]S3 [0]S [436]S0 ...` → `[0]S [0]S0 [435]S0 ...` (the
  run of 436 is now the first block) and the counter went on. (The long run used a scratch copy of the same code.)
- **Trusted**: no halt in 10^9 steps (C); n-gram CPS fails at widths 3..7.

## Notes for later

The second pass aimed at a full proof and did not get one. What is missing, precisely:

1. **No regular digit language found that is closed.** `py/closure.py ngram N [E MO]` searches for the smallest
   n-gram language over (wall, run class) that contains an early sample and is closed under the window rules
   (every place a sweep can happen, run symbolically). All variants tried fail (heuristic search, open):
   - classes 0, 1, ≥2, bigrams and trigrams: the language drifts into `S1[0] S1[0]`, `[0]S [0]S [0]S`-like
     windows (the head keeps touching the context, or the result leaves the vocabulary);
   - classes 0, 1 and ≥2 by residue mod 4, the first digit marked, compounds `T0 = S[0]S0`, `T1 = S[0]S1` as
     walls: 536 bigrams, then windows with X5 or X6 next to an S1 of run 0, which the real run never shows;
   - a cell-level closed tape language: windows of K cells fail (n-gram CPS, widths 3..7); far-to-near block
     trackers (windows of 2..6 blocks, runs of 100 counted to 2) exceed 4·10^5 abstract configurations without
     closing, far beyond what `decide` can check.
2. **Why: the safe mergers depend on arithmetic between neighbours.** An S1 of run 0 merges safely only after S,
   S3 or S2. With phases S0..S3 = 0..3, for neighbouring digits y x (both S0..S3) the quantity
   `K = phase(y) + run(x) + [x is S2 or S3] mod 4` does not change while both live (x's run drops at its S1→S2
   step, y steps at x's S3→S0 carry), and when x's run reaches 0 the left neighbour is in phase K. Counted over the
   first 3·10^5 sweeps (`py/closure.py kinv`): K is 2 or 3 in 2,091,564 of 2,092,788 neighbour pairs; the 1,224
   others all have y inside an `S[0]S0`/`S[0]S1` compound, which merges before K matters. Also
   `last run ≡ phase(last digit) mod 4` (all but 12 samples). (Heuristic.) So the invariant must at least carry
   runs mod 4 together with the neighbour's phase, and also say what K is for X6, the `S0[0]S` it turns into, and
   the compounds; the bigram search with mod-4 classes loses it through those (over-approximation at the
   compounds and X6), and nothing beyond bigrams of residues has been made to close.
3. **Chains with a run of 0.** The `seqtm` chain `[ (100)^c 1 0 0 1 0 1 0 ]^ts` has every S3 at run ≥ 1. Chains
   with S3 of run 0 occur (after S2, at the left end); `[ (100)^c 1 0 1 0 ]^ts` (c ≥ 0) fails in `seqtm`
   (`TouchContext`): it needs a list of two kinds of block, or a separate rule per position.
4. **Assembly** (not started, waits on 1 and 3): an encoding of digit lists as the left tape, `rep_rotate`
   equalities from each rule's end tape (`(010)^c 0 1 0 0 0 1 0` form) back to the encoding, a Lean predicate for
   the language, a proof that every word of it has a rule that applies (stop, chain, context), and induction over
   sample points with `TM.not_halts_of_forall`.

## A second start: `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` (25 December 2026)

`1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` is this table started in state E: its table has one other move, which only saves two
steps (Lean: `halts_iff_blank` in [its folder](../1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA/README.md), `lean/Twin.lean`). The digits, the sweep rules and
the merger table are the same. A proof by a closed set of digit configurations should be tried for both starts at once.

## Reproduce

```sh
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/digits.py check 2e8       # digit model vs direct run
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/digits.py far 1e6 300000 50000
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/closure.py kinv 3e5      # the mod-4 relation
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/closure.py ngram 2        # closure search: fails
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/sweeps.py > holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/lean/Sweeps.lean
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/rules.py > holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/lean/Rules.lean
```

## Deep exact run

No halt in the first 1.77x10^19 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 6 cells ran
from blank tape to step 17,748,289,296,345,434,315. It is exact, and at this block size it agrees with the
direct simulator after 2,000,017,009 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Long accelerated run (16 November 2026)

**Trusted, bounded: no halt in the first 2.88·10^90 steps.** The digit model of `py/digits.py` was run many sweeps
at a time by the macro code of the sibling machine,
`holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/macro4.py`, with the `twin` argument. See that README for
the method: hierarchical macros `Inc(k)`, derived symbolically once per window shape, and repeated macros applied K
at once. Every macro is a symbolic run of `digits.py` sweeps.

- **Two walls `digits.py` does not list.** The parser stopped twice on a tape it could not read. In both cases the
  fix was a new name for a wall, added to the parser's list, so it could read more tapes. Neither name is a rule:
  the sweeps are still symbolic runs of the machine.
  - Near 4.07·10^20 steps, `U` = `11000`. It appears after a carry through `[0]S1` under a chain of `S3`.
  - Near 4.09·10^20 steps, `V` = `1110`. It is what the U leaves behind under the next carry.
  - Both walls later wore away, and the end state has only S walls.
- **Tests** (states and step counts at every landing point, against plain `digits.py` sweeps, 0 mismatches):
  - 1.68·10^7 sweeps across the V event;
  - 1.05·10^6 sweeps from the final state.
- **Run.** It starts at the sample 3.0·10^7 steps. 1.68·10^10 sweeps took it to 4.07·10^20 steps (U), then on to
  4.09·10^20 steps (V). After V was added, 1,500 s on one core took it to
  **2,878,675,879,048,207,324,504,657,069,243,168,546,249,077,482,525,580,885,987,708,980,697,798,567,911,691,014,460,739,115
  ≈ 2.88·10^90 steps** (1.8·10^45 sweeps). There was no halt, and no other window that could not be read back.
  214,395 macros were derived and applied 5.3 million times. The end tape begins `[0]S [218]S0 [16464]S2 [5888]S3 ...`.

```sh
python3 holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/macro4.py test 3e7 1000000 twin
python3 holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/macro4.py run 3e7 3600 twin.pkl twin
```

## Top-part forecast (21 November 2026, group C)

**Exact bound unchanged** (region-memo 1.19·10^283). **Forecast: no halt at any top-level timer event for 1.09·10^6 overflow
cycles after 2.88·10^90 steps** (trusted computation of a reduced model; the reduction is an argument checked on data).

- **Method** (`py/forecast.py`, code in `holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/forecast.py` and `cmacro.py`). The digit model counts at the bottom, and a carry reaches a digit only through carry walls, so the first P digits (the *top part*) see only carries arriving from below; the lower part decides only *when*. The top part is therefore followed alone: the top P digits of an exact state are kept, the rest is replaced by 3 zero digits with runs of 10^60 (the *reduced model*), and the reduced tape is run by `cmacro.py`, an exact macro engine over the same digits.py window rules (macro keys hold only walls, small runs and parities; every comparison on a big run is recorded as a linear condition and checked at each application). One overflow cycle of the top part is a translation of its runs while none is near exhaustion, so K cycles are jumped at once (top += K·D); near an exhaustion the cycles are run one by one. A merge at index j changes only digits j-1 and j, so the forecast of the top part holds until the real run at index P-1 (lifetime run/|D|) is used up. The forecast says nothing about step counts (they depend on the lower part) and assumes the lower part keeps delivering carries, which is what every exact run so far shows. 
- Check of the reduction from the 2.88·10^90 state (P = 40): 20 top events of the exact run (200 s) agree with the reduced model.
- Forecast from the 16 November state at 2.88·10^90 (top `[0]S [218]S0 [16464]S2 [5888]S3 [1648259]S2 ...`): a cycle moves the
  run at index i by -4^(i-1). With P = 19 (horizon: index 18, 1.09·10^6 cycles): the left-edge run 218 is used up at cycle 216,
  the run 5,888 at cycle 812, the next ones at 11,735, 15,803 (left edge again), 26,726, 37,649, ...; 117 non-translation
  cycles in all, every one an ordinary merge, no STOP. (P = 40 to 4.46·10^6 cycles, horizon 5.9·10^3, also no STOP.)
- Next deciding event: the horizon, the run at index 18 (cycle ~1.09·10^6).

```sh
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/forecast.py test      # about 7 minutes
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/forecast.py run saved 19 3 1.09e6 900 out.pkl
```

## Long region-memo run (24 November 2026)

**Trusted, bounded: no halt in the first 5.32·10^323 steps.** `python3 tools/py/bbtools/regaccel.py 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC--- 3 16200 mirror`, one
uninterrupted run of 4.5 hours on one core (the step count is in `data/regaccel_16200s.json`). Memory grew to about 0.8 GB.
Do not resume `regaccel.Sim.run` after it returns on its time limit: the `Budget` exception can leave the tape
half-updated, and chunked runs resumed that way reported false halts (seen here on both machines, at different
places each time).

## Neighbour invariant K (24 November 2026)

**Kernel (abstract digit model): K is conserved, and it fixes the kind of every merge in advance.** For neighbouring
digits y x (both S0..S3),

    K = phase(y) + run(x) + [x is S2 or S3]   mod 4

does not change while both digits live: S0→S1 and S2→S3 change nothing in it, S1→S2 takes one from run(x) and adds
one to the indicator, and S3→S0 takes one from the indicator and carries one into y. When x's run is used up (x in
S1, run 0, a carry arriving) y is in phase K. So the merge a pair will end with (after S2: X6; after S3: S and S0;
after S0: X5; after S1: the wall `11000`, U) is decided when the pair is created.

- `lean/Invariant.lean`: `carry_K` (one carry), `iter_K` (any number of carries without a merge), `merge_phase`
  (at the merge y is in phase K). The model is the pair (phase y, phase x, run x) and the carry rule of the sweep
  theorems in `lean/Sweeps.lean`. The link between the two (that the tape's sweeps act on pairs this way) is read off
  the sweep theorems, not proved as one statement.
- Checked on the digit model (`python3 holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/invariant.py check 1e5 twin`): in
  98,667 plain sweeps out of 10^5 (no merge, birth or special wall), K changed in 0 of 617,671 neighbour pairs.
- **The mod-4 relation of the Notes does not hold at depth.** Early on K is 2 or 3 (the safe merges, after S2 or S3).
  In the 2.88·10^90 state (`py/state_2.88e90.json`) the 74 neighbour pairs have K = 0, 1, 2, 3 in 17, 19, 18 and 20
  of them (`invariant.py states`). So the merges after S0 and S1 are not avoided at depth. They do occur: the U and V
  walls of the 16 November run come from them, and in the 21 November forecast the digit with run 0 at cycle
  584,625 (`[995904]S0 [0]S0`, K = 0) merges after an S0 and is absorbed. A closed language therefore has to contain
  all four merge kinds and what follows them, not exclude two of them.
- Births: a digit born at an overflow normally has K = 3 with the digit before it. Its run is the old last run, and
  the last run is 3 mod 4 when the last digit is S3 (`last run ≡ phase(last digit) mod 4` holds at all but 12 samples,
  Notes item 2). So pairs with K ≠ 3 come mostly from merges.

## Merger table and drift (8 December 2026)

**Trusted (symbolic runs): every halt goes through one kind of merger, and only when the next digit is nearly used
up too.** This is the method of the base-5 wall counters (`1RB0RC_1LC0RD_0LD0LC_1RE0LA_*`) applied here.

- **Random tapes do halt.** Digit tapes with random walls S0..S3 and random runs, run directly: 9 of 400 halt within
  2·10^7 steps even when every run is at least 8 (24 of 400 with runs from 0). So no table of single events closes;
  halting needs a coincidence, as in the base-5 family. (scratch `rnd.c` in the project's `wc4-merger` folder)
- **The merger table** (`py/merger_table.py table`): 15,960 exact digit-model cases. An S1 with left run 0 takes a
  carry from an S3 with run r and merges into its left wall y; y is S or S0..S3 with run 0, 1, 2 or large, the wall
  before y is any of S0..S3 or the left end, r is 0..6 or large, and the digit after the S3 is absent or any of
  S0..S3 with run 0..3 or large. Sweeps run until every wall is S or S0..S3 again. Result: 15,409 return, **551 halt,
  and all 551 go through the wall U = `11000`**, which is made only when an S1 of run 0 merges after an S1 (K = 1 in
  the Neighbour invariant section). The U turns into V = `1110` and wears away after two carries, unless the digit
  right of it (z) runs out first; then walls such as `1100000`, `111000` or `11110` appear, then `1100`, and the next carry halts (F
  reads 1). The halting cases are listed in `data/merger_table_halts.txt`.
  - With y = S1 (the U is made at once): halts only when z's run r is 0, 1 or 2 (494 cases); for r ≥ 3 all return.
    Whether r ≤ 2 halts depends on the digit after z, never on anything left of y.
  - With y = S, S2 or S3 (57 halts): the first merger is harmless but leaves an S1 of run 0 after an S1 a few carries
    later, which makes a U next to a nearly used-up digit. These are two mergers close together.
- **Drift** (`lean/Drift.lean`, kernel, abstract digit model like `lean/Invariant.lean`): for neighbours x z, with
  `life(p, r) = 4(r + [p ≥ 2]) + 2 − p` (carries until a digit merges),
  `Δ = life(z) − 4·life(x) + phase(z)` does not change while both live (`carry_drift`, `iter_drift`), and when x
  merges z is S0 with run r and Δ = 4r + 2 (`drift_at_merge`). So the halting condition above is
  **K(y, x) = 1 and Δ(x, z) ∈ {2, 6, 10}**, and both numbers are fixed as soon as y, x, z are neighbours (until one
  of y or z merges first and the neighbours change). Checked on the digit model from the 2·10^7-step sample: Δ
  unchanged in 629,250 of 629,255 pair-sweeps over 99,734 plain sweeps (the 5 others are at one left-end overflow,
  which re-indexes the pairs).
- **At 2.88·10^90 steps** (`py/merger_table.py drift py/state_2.88e90.json`): 19 of the 74 triples have K = 1, 5 of
  those have Δ > 0 (x merges first), and the smallest such Δ is 995,918,171,871,079,394. A halt would need a new
  neighbour triple, made by a merger or a birth, to land on Δ ∈ {2, 6, 10} with K = 1.

**What this gives.** A reduction checked on data, not a proof: *the machine halts only if some S1 of run 0 merges
after an S1 while its right neighbour has run at most 2.* The base-4 counter is therefore in the same class as the
base-5 wall counters (two exceptional events close together). Not yet proved: that the table covers every
neighbourhood that occurs (a third digit to the right with a small run, two exotic walls side by side), and a Lean
statement linking the drift model to the tape. Δ values are not random: several at 2.88·10^90 are within 10^5 of a
power of 2 (for example 137,438,953,434 ≈ 2^37), which suggests that births set Δ by powers of 4; working out Δ at
births and mergers is the next step toward odds or a proof.

```sh
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/merger_table.py table /tmp/mt.txt     # a few minutes, 4 cores
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/merger_table.py drift holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/state_2.88e90.json
```

## How births and mergers set K and the drift (9 December 2026)

**Rules (Lean, kernel, abstract digit model; checked on the exact digit model): every new neighbour pair gets its K
and Δ from the old ones by a fixed formula.** K and Δ (sections above) do not change while two neighbours live, so
they change only when a digit is born or dies. Write `w y x z v` for neighbouring digits, x the one that dies (an S1
of run 0 taking a carry from z, which is S3 with run rz and steps to S0). Then Δ(x, z) = 4rz + 2 and K(y, x) is the
phase of y, so one of four mergers happens; each is standard again (walls S0..S3 only) two carries at y later:

| event | y before | after | new K | new Δ |
|---|---|---|---|---|
| birth (overflow) | | newborn `[L]S1` after the old lowest digit `[r]S0` | 3 | 4L − 16r − 6 |
| y in S3 (K = 3) | `[a]S3` | `[a]S [0]S0` → `[a]S0`; x gone | (w,y'): K − 1; (y',z): K(x,z) | (w,y'): Δ − 4; (y',z): Δ(y,x) + Δ(x,z) − 6 |
| y in S2 (K = 2) | `[a]S2` | X6 → `[a]S0 [0]S` → `[a]S1`, a birth at the bottom; x gone | (w,y'): K − 1; (y',z): K(x,z) + 1 | (w,y'): Δ − 4; (y',z): Δ(y,x) + Δ(x,z) + 2 |
| y in S0 (K = 0) | `[a]S0` | X5 → `[a+1]S` → z swallows y: `[a+rz−1]S0`, w takes a carry, a birth; x, z gone | (w,y'): K + rz; (y',v): K(z,v) | (w,y'): Δ + Δ(x,z) − 2; (y',v): Δ(y,x) + Δ(z,v) − 10 |
| y in S1 (K = 1) | `[a]S1` | U → V → z swallows y: `[a+rz−1]S0`; x, z gone (if rz ≥ 3; else halt) | (w,y'): K + rz − 1; (y',v): K(z,v) | (w,y'): Δ + Δ(x,z) − 6; (y',v): Δ(y,x) + Δ(z,v) − 14 |

- `lean/Events.lean`: `birth` (with `overflow_L`: the last run is 3 mod 4 at an overflow, because last run + 3·phase
  of the lowest digit is 0 mod 4 from a birth on), `death_s3`, `death_s2`, `death_s0`, `death_s1`, `swallow_right`.
  The states after each event are read off the sweep theorems (`merge_s3_s1`, `merge_s_s1`, `merge_s2_s1`,
  `sweep_x6`, `sweep_x5`) and off digit-model runs (the X5 and U/V endings have no Lean sweep theorem); the link is not
  one Lean statement, as for `lean/Drift.lean`.
- Checked on the exact digit model (`py/drift_events.py`, trusted): 2,000 random quiet neighbourhoods
  `[0]S [u] w y [0]S1 [rz]S3 (S3)^m`, m = 0..3 below z, runs 20..400 (`rules 2000 7`): all 1,966 agree with the
  table; the other 34 are one left-end case, an X5 merger whose carry to w runs off the top of the tape (w the first
  digit and in S3), which goes on as an overflow instead. From the sample at 2·10^7 steps, 3·10^6 sweeps of the live
  run (`live 2e7 3e6`): every change of the neighbour invariants, 13 births, 7 deaths after S3 and 1 after S2,
  agrees.
- **Δ is a gap between deaths.** Δ(x, z) is the number of carries z still takes after x dies (x dies first when
  Δ > 0). When x dies, the gaps on its two sides add up, Δ(y, x) + Δ(x, z), plus a constant. K is 3 for every pair a
  birth makes; K(w, y) changes only when y's right neighbour dies (by −1 when y is then S3 or S2, by rz when S0, by
  rz − 1 when S1), and the pair made by a death gets K(x, z) or K(x, z) + 1. So the pairs with K = 1, the only ones
  whose merger can halt, are all made or moved by mergers, never by births.

**Deep run of the dangerous pairs (trusted, exact).** By the merger table the machine can halt only at the death of
an x with K(y, x) = 1 and Δ(x, z) ∈ {2, 6, 10}. `py/drift_events.py danger` ran the exact macro engine
(`macro4.py twin`, the same code as the 16 November run) from 3·10^7 steps for 1,500 s and, at every landing point,
listed every triple y x z with K(y,x) = 1 and x dying before both neighbours (Δ(y,x) < 0 < Δ(x,z)):

- To **1.49·10^90 steps** (1.2·10^45 sweeps, 3.57·10^6 landing points): 512 neighbour pairs seen (K = 0, 1, 2, 3:
  62, 67, 136, 247) and 20 dangerous triples from 16 distinct pairs (y, x). The smallest Δ(x, z) is **74,718** (z's
  run 18,679 at x's death), first seen near 1.6·10^14 steps; the next is 214,567,902 (near 8·10^27 steps), and every
  other one is above 6·10^9; those first seen after 10^60 steps are above 2·10^30. All were within 15 digits of the
  bottom.
- The same scan over the top-part forecast of 21 November (`py/forecast.py`, P = 19, 1.09·10^6 overflow cycles after
  2.88·10^90 steps; `drift_events.py top 19 1.09e6 1500`): 11 dangerous triples from 5 pairs, all 13 to 17 digits
  from the top, the smallest Δ(x, z) 490,494,176,190. Some Δ(x, z) are seen several times, 4 apart: the rule
  (w, y'): Δ − 4 at work, a death further down changing z.

**What this gives.** Δ at a dangerous death is a sum of earlier gaps plus small constants, and the gaps grow with
the run: the closest approach ever, Δ = 74,718, was passed near 10^15 steps. Heuristic odds (not a proof): if z's run
at such a death were spread evenly up to its size, each dangerous death would halt with chance about 12/Δ. Summed
over the pairs seen (smallest Δ of each): 1.6·10^-4 for the exact run, all but 6·10^-8 of it from the 74,718 pair
at 10^14 to 10^15 steps, inside the exact no-halt bound; 2.7·10^-11 for the top part over 1.09·10^6 cycles. Near the
top the gaps scale with the top runs, which grow at every left-end event. This is the picture of the base-5
counters: a halt needs a coincidence whose chance shrinks as the run goes on. A proof would need an argument that
the sums of gaps never land on 2, 6 or 10; the rules above are the bookkeeping such an argument would start from.

```sh
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/drift_events.py rules 2000 7     # about 2 minutes
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/drift_events.py live 2e7 3e6    # about 3 minutes
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/drift_events.py danger 3e7 1500 # 25 minutes, 1.8 GB
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/drift_events.py top 19 1.09e6 1500 # about 2 minutes
```

**Correction (27 December 2026): the gaps do not simply grow with the run.** Measured to 10^1104 sweeps with `py/gaps.py` of
[`1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA`](../1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA/README.md): a dangerous Δ(x, z) has the size of sweeps/4^p, where z has p digits
on its right, and is spread evenly up to that size. In the bulk of the tape this is huge, but near the left end the sizes
are only about 4^i times the number of overflows a digit lives (i the index from the left). So nearly all of the remaining chance lies in the top digits. The left end has now been followed much further, see the next note.

**The left end for 10^25 overflows (27 December 2026).** `py/leftend.py` of [`1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA`](../1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA/README.md)
(section "The left end for ...") follows the 40 leftmost digits without a halt and leaves a rough chance of about 10^-23. It also limits the forecast of 21
November above: after each merge one digit of the made-up lower part moves up among the P reported digits, runs out too early there, and is counted as a
timer event. Of the 117 events up to cycle 1.09·10^6 only six are merges of the real top digits, at cycles 222, 821, 15,816, 63,562, 203,006 and
584,646 (each up to a few cycles). The conclusion, no halt, stays.

## Event engine to the next top digit (14 December 2026)

**Trusted, bounded: no halt in the first 1.29·10^5723 steps** (exact step count in `data/event_run_16500.json`),
up from 5.32·10^323. The run passes the forecast's next top digit exactly: the left-edge run is used up at cycle
15,807 after the 2.88·10^90 state (forecast of 21 November: 15,803), at about 10^5490 steps, and the next run,
1,564,733, becomes the top. No merger in the run comes near the halting arm.

- **Method** (`py/event_engine.py`, `py/event_driver.py`, `py/event_hunt.py`). A *plain* sweep is one whose carry
  reaches only digits S0..S3 with run at least 1. Over N plain sweeps the digits are base-4 addition, a digit's run
  drops by one at each of its S1→S2 steps, the last run grows by N, and the steps are
  `20 + 8·last + Σ_chain (8·run + 10)` per sweep, so N plain sweeps (the PR 83/89 odometer jump) are one
  closed-form update, steps included. The next non-plain sweep (a carry reaching a run-0 digit, a wall that is not
  S0..S3, or the left end) is found in closed form from each digit's position, phase and run, and is done as one
  exact `digits.py` sweep. A long carry chain of big-run S3 digits is cut out of that sweep's window and put back;
  what a cut digit becomes and costs is read off two extra symbolic sweeps with one such digit put back.
  `event_driver.py` also jumps local cycles that repeat with a constant run drift (none occur on this machine).
- **Checks.** From the sample at 3·10^7 steps the engine reaches the 16 November state at 2.88·10^90 steps
  (`py/state_2.88e90.json`, made by `macro4.py twin`) in about 1 s, with the same digits, last run and step count
  (`event_hunt.py cross m1`); it agrees with plain `digits.py` sweeps at every landing point (`test m1 50`:
  50 landing points, 0 mismatches); random long-chain windows give the same sweep cut and uncut.
- **Run** (longrun job `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC----next-top-digit`, 56 minutes): 16,500 overflow
  cycles after 2.88·10^90 steps, 101,570 exact events, 4,754 digits at the end (top
  `[0]S [1564039]S0 [2272541]S0 [2983959]S0 ...`). Top events: the left-edge run 218 used up at cycle 218
  (10^161 steps), the run 5,888 at cycle 815 (10^344), a merge at index 18 at cycle 1,006, the left-edge run at
  cycle 15,807 (10^5490). The forecast's cycle numbers count overflows from a slightly different point; the order
  and kind of the events agree.
- **The halting arm.** By the merger table a halt needs a carry into an S1 of run 0 whose left neighbour is S1 (K = 1)
  while the right neighbour's run is at most 2. The run has 939 such mergers; the smallest right-neighbour run
  is about 10^43 (at 10^95.7 steps, just after the start), and they grow with depth. The other carries into an S1 of
  run 0: 9,491 after S3, 9,493 after the left-end S, 3,300 after S2, 447 after S0.
- **Why the next one is out of reach.** The new top run 1,564,733 loses one per cycle, so the next top digit is
  about 1.56·10^6 cycles away, near 10^560000 steps, with about 5·10^5 digits: beyond an exact run on one core
  (each event costs time in proportion to the number of digits). The top-part forecast covers it instead.

```sh
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/event_hunt.py cross m1     # about 1 s
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/event_hunt.py test m1 50   # about 20 s
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/event_hunt.py run m1 1000 600  # top events, ~1 min
```

## 10^6000 steps in Lean, for both starts of this table (27 December 2026)

**Lean, compiled code: no halt in the first 10^6000 steps**, for this machine (`blank_runs_long`) and for
`1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` (`sib_runs_long`). `lean/Run.lean` is a proved program on the list of digits (wall, run),
seen from the right end. One round is two moves.

- **Many sweeps at once** (`prep`, `adv`, `many_ge`). The number shown by the digits S0..S3 goes up to the largest value at which no
  carry has met a digit without a run or a wall of another kind. The run left of a digit whose own number goes from `v` to `u` loses
  `(u + 2)/4 - (v + 2)/4` copies. `n` sweeps take at least 2n² steps, because the last run gains a copy in each.
- **One sweep of any kind** (`turn`, `turn_spec`). Read an S3 = `1010` as two words `10`. Going left, the head passes any number of `10`
  without a run and one `10` with a run in one rule (`down`). Where it meets another wall it turns, and that is run cell by
  cell in a window of 3, 6 or 12 digits, whatever stands outside (`win_spec`). Going right, the head is in state E or in state A,
  and **every `10` it passes switches the two; a switch from A to E leaves an S0** (`upE`, `upA`, `pass_spec`). At the right end
  state E makes the last run longer, and state A leaves a new digit S1: a birth (`fin_spec`).

So one function covers every sweep the run has met, for chains of any length, and S3 digits of run 0 need no rules of their own (the gap
named in point 3 of the notes on closed sets above). In 110,000 rounds from each start the window always was large enough. The bound counts only
the last run's part of each sweep, so it is a little below the true step count.

`lean/Sibling.lean` carries the count over to the other machine: one of its steps is one step here or three (`sib_sim`).
`lean/check_long.sh` checks both runs, about 9 minutes each; the time grows a little faster than the square of the number of rounds.

## Pages

- [`pages/holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/explainer.html`](../../pages/holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/explainer.html)
- [`pages/holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/proof-status.html`](../../pages/holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/lean/check.sh
holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/lean/check_long.sh   # no halt in 10^6000 steps for both machines, compiled code, 9 min each
```
