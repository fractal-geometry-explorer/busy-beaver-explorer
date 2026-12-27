# 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA

bbchallenge id 153488. One of the six-state holdouts whose halting from blank tape is open. **A base-4 counter of
walls in a sea of `110`**, incremented from the right end; walls drift, merge and are born. Analyzed by hand
(group G02, two passes); the sample-to-sample rules are worked out exactly and the main ones are proved in Lean for
carry chains of any length. Whether it halts is still open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 1LC | 0RC |
| C | 1RA | 1LD |
| D | 0RB | 0LE |
| E | 1LC | 0LB |
| F | --- | 1LA |

## What it does

**Sample point**: A on the last 1 at the right end of the tape. There the tape is

    0^inf  (110)^r1 W1  (110)^r2 W2  ...  (110)^rk Wk  (110)^last  10 1 A>1  0^inf

a list of *digits* `(110)^r W` (a run of r words `110`, then a wall W), then the last run. The walls:

| wall | cells | role |
|---|---|---|
| W0 | `11110` | digit 0 (its run r is odd) |
| W1 | `1100` | digit 1 (r even) |
| W2 | `1100 110 11110` | digit 2 (r even) |
| W3 | `1100 1100` | digit 3 (r even) |
| U | `11000` | a digit just reset by an overflow |
| T | `1110` | a U that has received one carry |
| S | `10` | the `10` at the left end (and a few other places): a digit with run 0 |

Example (step 1,999,977,989; the first-pass README's `1 2/2 2x22 ...` read as digits):

    [0]S [0]W1 [22]W1 [27]W0 [394]W3 [356]W3 [14920]W1 [4455]

**One sweep = add one.** The head starts at the right end, walks left across the *carry chain* (the W3 digits next to
the end), changes the first other digit (the *stop*) and walks back, turning every W3 of the chain into W0. The head
never goes further left than the stop, so most sweeps are short; it reaches the left end only when every digit is W3.
In digit form (left runs in brackets; `lean/Sweeps.lean`, any chain length):

| rule | before (stop, chain) | after |
|---|---|---|
| `sweep_w0` | `[2a+1]W0 [2c1]W3 ... [2cj]W3 [2z+1]` | `[2a]W1 [2c1+3]W0 [2c2+1]W0 ... [2z+1]` (j=0: last run 2z+3) |
| `sweep_w1` | `[2a+2]W1` + chain | `[2a]W2 [2c1+1]W0 [2c2+1]W0 ...` |
| `sweep_w2` | `[2a]W2` + chain | `[2a]W3 [2c1+3]W0 [2c2+1]W0 ...` (j=0: last run +2) |

So each digit cycles W0 → W1 → W2 → W3 → W0 (with a carry), a base-4 counter whose lowest digit is next to the head;
the wall positions are the digits' *places*. A digit's own left run goes −1, −2, 0, +3 around its cycle (net 0), but
the digit to its left takes 2 from it at each of its own W1→W2 and W3→W0 steps: **the run between two walls shrinks
by 4 per cycle of the left wall.** The last run grows by one word per sweep (the √t side of the run); the counter
overflows rarely (the log side).

**Edge events** (all found by the digit simulator below, each a symbolic run; the starred ones are Lean theorems):

- *Merger* (a run used up). A W1 with left run 0 that receives a carry cannot shorten its run: after a W0
  (`merge_w0_w1`\*) the two walls become one W0 with left run 2a+3 (one digit fewer); after a W2
  (`merge_w2_w1`\*) they become W1 and W0 with left run 3. Runs of 0 elsewhere (`W2 W2`, `W2 W3`, `W3 W0` ...) are
  harmless.
- *Overflow*. With the top `0^inf 10 1100` and every digit W3, the carry runs off the left: every W3 becomes U, the
  top becomes `0^inf 11110`, and a new digit `W1 [1]` is born at the right end (the sample right after ends in
  `1110 1 A> 1` instead of `10 1 A> 1`). Example, step 18,340,104:
  `[0]S [0]W1 [36]W3 [84]W3 [32]W3 [738]W3 [1153]` → `[0]W0 [0]U [37]U [85]U [33]U [737]U [1151]W1 [1]`.
- *Re-initialisation* after an overflow: a T walks left through the U's, `[b]U [a]T` + carry → `[b]T [a−1]W1`
  (`sweep_u_t`\*), one U per carry that reaches the T. When the T reaches the top, the top cycles
  `0^inf 11110 1110` (`[0]W0 [0]T`) → `0^inf 1100` (`[0]W1`) → `0^inf 10 110 11110` (`[0]S [1]W0`, `prefix_w1`\*)
  → `0^inf 10 1100` (`[0]S [0]W1`, `prefix_10_w0`\*) → overflow, one step per carry that reaches the top.
- *The left edge*. The first run behind the top loses 4 per overflow (43, 39, 35, ... at the first overflows) and
  is used up at about 6·10^9 steps: the top digits rearrange (`[0]W3 [1]W0 [1]W0 [257]W0 ...` →
  `[0]S [2]U [1]U [251]U ...`) and the next run (about 250) becomes the first. Nothing special happens: same rules.

**Halting**: F on a 0 is the only halt; F is entered only from A on a 1 moving left, so it halts iff `0 1 F> 1`
occurs (`halt_shape`). None of the rules above passes through that shape.

## Status

Open. The digit model is exact (checked against the direct run), and it has been run to 8.6·10^15 steps without a
halt or an unknown event, but the closure (a set of digit configurations that maps into itself) is not assembled.

- **Lean, kernel**: `lean/Sweeps.lean` (from `py/sweeps.py`, with `lean/Seq.lean` for lists): `sweep_w0`,
  `sweep_w1`, `sweep_w2`, `merge_w0_w1`, `merge_w2_w1`, `sweep_u_t`, `prefix_w1`, `prefix_10_w0`: each is one sweep
  for every value of the runs, **every carry chain ts (any length)** and every tape L beyond the stop.
  `lean/Rules.lean`: the shift rules of the sweeps and the halting shape. `lean/Blank.lean`: no halt in 10^7 steps.
- **Trusted** (`py/digits.py`): the digit simulator — each sweep a symbolic run of the machine on a window, cached by
  the window's shape — agrees with the direct run at all 30,218 sample points up to 2·10^9 steps (states and step
  counts); from there it ran 6.8·10^7 sweeps more, to 8.6·10^15 steps: no halt, no unknown shape, 22 overflows,
  using 303 window rules (72 shapes up to the length of the carry chain).
  (The long run was made with the scratch predecessor of `py/digits.py`, the same method; the 30,218-sample
  comparison was redone with the code of `py/digits.py`: 0 mismatches.)
- **Trusted**: no halt in 10^9 steps (C).

## Notes for later

What a non-halting proof still needs, and where it is blocked:

1. **The overflow for any chain length.** `seqtm` can cross the chain leftwards but not back: after the top, the
   head comes back in state C over `(110110)^c 11011011`, and the one-block run needs a re-bracketing that `seqtm`
   does not do (`symtm` with `rotate=True` does it for fixed lengths). Either teach `seqtm` to rotate, or write the
   chain element in another bracketing for this rule.
2. **The language.** Unconstrained digit lists are not closed: a T or U elsewhere than right after the top / a U,
   or runs of the wrong parity, lead to runs that touch unknown tape. The reachable configurations (as observed) have
   (a) U's only in one block right after the top, then at most one T; (b) the parities of the table; (c) runs of
   0 only in a few adjacent pairs (`W0 W1`, `W2 W1`, `W2 W2`, `W2 W3`, `W3 W1`, `S W1`, `T W1` ...). A bigram language
   over (wall, run class 0/1/2/.../≥6) with the left neighbour as context is the candidate; checking it means
   running every window case symbolically (the script `py/digits.py` already derives the cases one by one).
3. **Assembly in Lean.** An encoding `enc : List Digit → Tape` written exactly as `seqtm` writes the left tape, one
   rule theorem per case of item 2, and `rep_rotate` equalities between the end tapes the rules write and `enc` of
   the next configuration; then `TM.not_halts_of_forall` with induction over sample points.

## Reproduce

```sh
python3 holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/digits.py check 3e6        # digit model vs direct run
python3 holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/digits.py far 1e6 300000 50000
python3 holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/sweeps.py > holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/lean/Sweeps.lean
python3 holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/rules.py > holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/lean/Rules.lean
gcc -O2 -o tok holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/c/tok.c && ./tok 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA 2000000000 A 1 R 0 100000000 0 > samples.txt
gcc -O2 -o nbhd holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/c/nbhd.c && ./nbhd 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA 1000000000 F 1
```

## Deep exact run

No halt in the first 4.48x10^19 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 6 cells ran
from blank tape to step 44,851,509,440,286,316,893. It is exact, and at this block size it agrees with the
direct simulator after 2,000,027,050 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Long accelerated run (16 November 2026)

**Trusted, bounded: no halt in the first 3.55·10^38 steps.** `py/macro4.py` runs the digit model of `py/digits.py`
many sweeps at a time. It does not change the model: every macro is a symbolic run of `digits.py` sweeps.

- **Macros.** `Inc(0)` is one sweep. `Inc(k)` repeats `Inc(k-1)` until the highest changed digit, counted from the
  bottom, is at least k. A macro is derived symbolically once per *window key*. The key holds the walls of the k+1
  lowest digits, and each run in it is either its exact value or "big" (≥ B(k, i) = 8 + 4^(k-i+1) below the top
  digit, ≥ 16 at the top and beyond it). The macro's effect is affine in the big runs, and a run is counted as big
  only when every comparison the sweeps make is decided over the whole region. A key whose sweeps meet a case that
  cannot be decided falls back to `Inc(k-1)`, and at level 0 to a plain sweep. KMAX = 64.
- **Cycles.** When the same macro key repeats with a constant drift D in the runs, K rounds are applied at once. K
  is the largest number for which every run that moves stays above its threshold. The state at round K is checked
  to give the same key again.
- **Tests** (states and step counts at every landing point, against plain `digits.py` sweeps):
  - from 3·10^7 steps, 3.0·10^7 sweeps (2,855 landing points);
  - from the state at 5·10^19 steps, 10^6 sweeps (257 landing points, 42 cycle skips);
  - on the twin (below);
  - 0 mismatches in all of them.
- **Run.** It starts at the sample 3.0·10^7 steps. 1.6·10^11 sweeps took it to 3.81·10^22 steps, then 2.0·10^19
  sweeps more to **355,306,997,422,069,216,532,069,485,630,435,691,812 ≈ 3.55·10^38 steps**. There was no halt,
  and no window that could not be read back as digits. 20,981 macros were derived and applied 13.3 million times.
  The run passed the previous bounds (8.6·10^15 for the digit model, 4.48·10^19 for msim). At the end the tape is
  `[0]W0 [0]T [11336]W2 [3662]W3 [178638]W1 ...` with 34 runs, the largest about 5.2·10^18.
- The same code covers the twin 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC--- (`twin` argument). See that machine's
  README.

```sh
python3 holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/macro4.py test 3e7 30000000        # macros vs plain sweeps
python3 holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/macro4.py run 3e7 3600 main.pkl     # resumable checkpoint
```

## Top-part forecast and condition macros (21 November 2026, group C)

**Exact bound unchanged** (the region-memo bound 6.97·10^153 stands). **Forecast: no halt at any top-level timer event for at
least 2.26·10^6 overflow cycles after 4.79·10^63 steps** (trusted computation of a reduced model; the reduction is an argument
checked on data, not a proof).

- `py/cmacro.py` (exact): from the 16 November state at 3.55·10^38 it reached step
  4,793,665,653,522,497,960,519,246,549,042,984,084,070,144,923,733,051,616,030,988,496 (4.79·10^63) in 600 s, passing the
  first top-level timer events of that state (its top runs 11,336, 3,662, 178,638 and 156,728 were used up and merged; the
  top run at 4.79·10^63 is 7,220,965, the former 8,273,482); no halt, no unknown window. Test: `python3 py/cmacro.py py/macro4.py test 3e7 2000000 main`
  (4,472 landing points, 2.0·10^6 sweeps, 0 mismatches against plain digits.py sweeps). It is not faster than regaccel at depth.
- **Method** (`py/forecast.py`, code in `holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/forecast.py` and `cmacro.py`). The digit model counts at the bottom, and a carry reaches a digit only through carry walls, so the first P digits (the *top part*) see only carries arriving from below; the lower part decides only *when*. The top part is therefore followed alone: the top P digits of an exact state are kept, the rest is replaced by 3 zero digits with runs of 10^60 (the *reduced model*), and the reduced tape is run by `cmacro.py`, an exact macro engine over the same digits.py window rules (macro keys hold only walls, small runs and parities; every comparison on a big run is recorded as a linear condition and checked at each application). One overflow cycle of the top part is a translation of its runs while none is near exhaustion, so K cycles are jumped at once (top += K·D); near an exhaustion the cycles are run one by one. A merge at index j changes only digits j-1 and j, so the forecast of the top part holds until the real run at index P-1 (lifetime run/|D|) is used up. The forecast says nothing about step counts (they depend on the lower part) and assumes the lower part keeps delivering carries, which is what every exact run so far shows. 
- Check of the reduction: from 3.55·10^38, the exact run and the reduced model (P = 16) give the same top 7 digits at all
  1,984 top events compared (to about 10^63): 0 mismatches. (P = 9 fails after 1,146 events, when merges bring the fake digits
  into the compared window, as expected.)
- Forecast from the exact state at 4.79·10^63 (52 digits, top `[0]W1 [7220965]W0 [419154193]W0 [9371979629]W0 [1116859675]W0
  [11231167]W0 ...`): one overflow cycle moves the run at index i by -4^i. With P = 42 (horizon: index 41, run 1.09·10^31,
  2.26·10^6 cycles) the timer events are at cycle 10,968 (index 5, the run 11,231,167, merge W0 W0), 1,742,014 (index 6) and
  1,805,240 (index 1, the left-edge run 7,220,965); all are ordinary merges. Continued to 1.1·10^8 cycles (two more: index 5 at
  60,257,693 and the left-edge run again at 99,372,823) under the argument that merges above index 41 only lengthen its life
  (x4 per merge). No STOP (halt, split or unparsed window) in any of it.
- Rough scale: the left-edge run lost 3,761 between 4.79·10^63 and the state of a 600 s region-memo run at 10^145 (where it
  is 7,217,204 words 110), about 940 cycles, so
  a cycle is about 0.087 decimal digits of steps at this depth; cycle 10,968 is near 10^1000 steps, cycle 2.26·10^6 near 10^200000.
- Next deciding event: the forecast's horizon (index 41 used up, after 2.26·10^6 cycles; or, with the extension, about
  1.1·10^8). Beyond it the top part depends on digits born after 4.79·10^63.

```sh
python3 holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/forecast.py test 60
python3 holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/forecast.py run saved 42 3 2.2e6 1700 out.pkl
```

## Long region-memo run (24 November 2026)

**Trusted, bounded: no halt in the first 2.08·10^227 steps.** `python3 tools/py/bbtools/regaccel.py 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA 6 16200 mirror`, one
uninterrupted run of 4.5 hours on one core (the step count is in `data/regaccel_16200s.json`). Memory grew to about 0.8 GB.
Do not resume `regaccel.Sim.run` after it returns on its time limit: the `Budget` exception can leave the tape
half-updated, and chunked runs resumed that way reported false halts (seen here on both machines, at different
places each time).

## Neighbour invariant Q (24 November 2026)

**Kernel (abstract digit model): a conserved quantity over three neighbouring digits, and only two kinds of merge
can come out of a cycle.** For digits w y x (left to right, all W0..W3),

    Q = run(x) + h(x) + g(y) + 4·phase(w)   mod 16,    h = (0, 1, 3, 3) for W0..W3,  g = (0, 0, 2, 2)

does not change while the three live. The run of x changes by -1, -2, 0, +3 at x's own steps, and by -2 at y's
steps W1→W2 and W3→W0 (the digit to the left takes 2), and w steps once per cycle of y; h, g and 4·phase(w) are
exactly what makes the sum constant. The run of x is odd exactly when x is W0.

- `lean/Invariant.lean`: `carry_Q` (one carry into x), `carry_parity`, and `merge_left`: a cycle of x that ends with
  x in W0 with run 1 (the next carry then finds a W1 with run 0, the merge case) leaves y in W0 or W2. These are
  the only two merges in the catalogue (`merge_w0_w1`, `merge_w2_w1`), so a third kind can only come from a W1 of
  run 0 that did not get there by a full cycle (for example a digit just made by a merge). At the merge, Q = 1 mod 4
  means y is W0 and Q = 3 mod 4 means y is W2, and in both cases w is in phase (Q - 1 - g(y))/4.
  The link to the tape is read off the sweep theorems of `lean/Sweeps.lean`, not proved as one statement.
- Checked on the digit model (`python3 py/invariant.py check 1e5`): in 61,990 plain sweeps out of 10^5, Q changed in
  0 of 286,401 neighbour triples.
- In the deep states Q is mostly 13 (14 of 28 triples at 3.55·10^38, 38 of 50 at 4.79·10^63, `py/invariant.py
  states`), so most coming merges are W0 [0]W1 with w in W3.

## Event engine past the first forecast top event (14 December 2026)

**Trusted, bounded: no halt in the first 6.40·10^996 steps** (exact count in `data/event_run_11053.json`), up from
2.08·10^227. The run passes the first top-level event of the 21 November forecast exactly where it was predicted:
at overflow cycle **10,968** after the 4.79·10^63 state, near 10^997 steps, the run 11,231,167 at index 5 is used
up and the digits around it merge. Every merge is one of the two catalogued kinds (`W0 [0]W1`, `W2 [0]W1`); no new
wall and no halt.

- **Method**: the event engine of the twin (`py/event_engine.py` here, driver and CLI in
  `../1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/event_hunt.py`; see the twin's README section "Event engine to
  the next top digit"). Here a plain sweep reaches only digits W0..W3 with run at least 4; over N of them a digit's
  run changes by −1, −2, 0, +3 at its own steps 0→1, 1→2, 2→3, 3→0 and by −2 at its left neighbour's steps 1→2 and
  3→0, the last run grows by 2 per sweep and loses 2 at the bottom digit's steps 1→2 and 3→0, and one sweep costs
  `11·last + (65 if the stop is W1 else 37) + Σ_chain (11·run + 50)` steps. This machine keeps small-run digit
  pairs that cycle locally for a long time (for example `[r]W1 [2]W1 → [r]W3 [1]W0 → ...`, the left run falling by 2
  per round), so the driver also jumps such cycles: when the reduced state (walls, runs below 64, parities) repeats
  three times with the same run drift, sweep count and second difference of steps, the cycle is applied K times
  at once while every falling run stays above 64.
- **Checks**: from the sample at 3·10^7 steps the engine reaches the 4.79·10^63 state of `cmacro.py`
  (`py/state_4.79e63.json`) with the same digits, last run and step count in about 10 s (`event_hunt.py cross m2`,
  55,321 exact events, 181 period jumps); it agrees with plain `digits.py` sweeps at 3,000 landing points
  (`event_hunt.py test m2 3000`), with and without period jumps.
- **Run** (longrun job `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA-next-top-digit`, about 5 hours): 11,053 overflow
  cycles after 4.79·10^63 steps, 5.49·10^6 exact events, 3,190 period jumps, 806 digits at the end (top
  `[0]W0 [0]U [7176753]U [418977349]U ...`, the left-edge run 7,220,965 down by 4 per cycle as forecast).
- **Next top digit**: the left-edge run is used up near cycle 1.8·10^6 (forecast 1,805,240), near 10^157000 steps:
  far beyond an exact run (the engine slows with the number of digits); the forecast covers it.

```sh
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/event_hunt.py cross m2        # about 10 s
python3 holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py/event_hunt.py test m2 3000    # about 30 s
```

## When it halts, the left end to 5.6·10^24 cycles, and a period of 14 cycles at the right end (27 December 2026)

All of this is trusted computation with the exact macro and event engines, not a proof. The question stays open. One *cycle* is two overflows. After it,
every wall is W0 again and the top is `[0]S [1]W0`. Digit i behind this top loses 4^i words per cycle, so run/4^i is its *life*, in cycles.

**When it halts** (`py/leftend.py cases`, `inner`).

- Two or three digits that run out close together **in the middle** of the tape never halted: 5,504 cases, with every residue of the first run and all small gaps
  between them.
- **At the left end** a halt needs the first digit a and the *third* digit c to run out in the same cycle with **c = 16a + 11** exactly, a ≡ 3 mod 4. Examples are
  a = 3, c = 59 and a = 7, c = 123, for every tested second run from 15 or 31 up, huge ones included. The only other halts found in 5,460 small cases have all three
  digits running out together, (5, 15, 65) and (7, 15, 71). The machine then reaches the top `1 00`, `[0]W3`, and the next overflow halts.
- 32,000 random tapes of the right shape gave 4 halts within 10^6 steps, all through that top.

**The left end alone** (`py/leftend.py follow 41`). As in the top-part forecast, the first digits of the 4.79·10^63 state are followed over filler digits. Here
the filler is made new every cycle and never runs out, and the program knows how many digits are still exact. Result: **no halt for 5.64·10^24 cycles**, 30 merges
(the forecast had 2.26·10^6, or 1.1·10^8 with an extra argument). It repeats all five merges of that forecast, at cycles 10,968, 1,742,014, 1,805,240, 60,257,693 and 99,372,823.
Check: from the 3.55·10^38 state it gives all 20 digits it calls exact of the 4.79·10^63 state, after 347 cycles (`check`).

**The right end repeats every 14 cycles** (`py/bottom.py steady`). As long as nothing runs out higher up, the lives of the last digits come back to

    ... 3869.33  3883.33  3897.33  3911.33  4608

after 14 cycles, to every digit printed, with one digit more. The digits left behind are *evenly spaced*, 14 cycles apart. A merge higher up
moves all digits behind it one or more places to the left, and each place multiplies their lives and their spacing by 4. This is why the deep state has a stretch of 29 digits with spacing
3584 = 14·4^4, and why the late merges above come at times that grow by exactly 4: the first digit of such a stretch runs out, and the rest is the same stretch, four times slower. Inside
a stretch the first and third digit are two spacings apart, so they cannot run out together.

**There are two kinds of merge** (`py/bottom.py kinds`). They are told apart by the last run before it ends, mod 4; the remainder mod 16 made no further difference.

- *Run 1 mod 4.* The digit x disappears, and everything behind it moves up one place.
- *Run 3 mod 4.* The left neighbour y starts a local cycle that uses up all carries until the whole run of y is gone. Meanwhile the top stands still, no digits
  are born, and the digits behind keep running out. At the end y has the life 16z − 4.5y (z the right neighbour of x). In the test this used up 9 digits.

**After a merge of the first kind the right end settles in one of 14 ways** (`py/bottom.py phases`). A digit with a run 1 mod 16 was made to run out at 28 successive cycles. The right end always came back to
4608, after 16 to 48 cycles, and what it left behind depends only on the position in the period (the second period gave the same lives):

| position | lives left behind the old stretch, before 4608 |
|---|---|
| 0 | 18190.83, 625.50, 220.17, 22951.83 |
| 1 | 26777.50, 157849.50, 136351.83 |
| 2 | 17223.72, 69277.17 |
| 3 | 31047.83 |
| 4 | 18379.83, 1882.50, 2014.83 |
| 5 | 16562.83, 8177.50, 9543.83 |
| 6 | 7944.17, 526919.83 |
| 7 | 18372.17, 113.50, 49.50, 935.83 |
| 8 | 18367.50, 39.50, 30907.50, 495997.83 |
| 9 | 16654.83, 7921649.50, 9428977.50, 155633.50, 749553.50, 70983.83 |
| 10 | 18290.39, 29916.17, 32033.50, 65029.17 |
| 11 | 30617.50, 161689.50, 385711.83 |
| 12 | 444569.50, 465049.50, 339103.83 |
| 13 | 18304.61, 1734.83, 710.83, 25132.17, 3978.50 |

After a merge of the second kind it also came back to 4608 in the one position tried. How the digits it leaves depend on the digits used up is not worked out.

**The whole tape as a list of timers** (`py/timers.py`). The program starts from the exact state at 4.79·10^63 steps and follows all digits, births included. Steady stretches are done in
closed form. At a merge only the digits nearby and the end of the tape are run exactly; about 150 digits with huge runs stand for each long stretch between them, and what happens to
them is applied to the whole stretch.

- *Check.* The full tape was run alongside through the first ten merges, both kinds included (17,776 cycles). All 1,305 digits agree: the lives to within 10^-12, and all last bits that the program claims to know.
- *A second period.* From cycle 19,148 to 53,052 the merges repeat every **8,476 cycles**. Each round has five merges and adds the same block of 596 digits, whose lives go up by 8,476 from
  block to block. This continues until a digit left from before that time runs out. The program finds such periods itself and can do many rounds at once.
- *One merge of the second kind can slow everything behind it.* In the one that ended at cycle 10,672 the digits behind it moved up nine places, so their lives became 4^9 times longer.
- *How far.* 43 merges, to cycle 76,515, with 5,438 digits, in about 45 minutes. At the next merge the unknown bits decide (two of three small tapes differ), so from there on the program would only follow a possible tape. The exact program below settles that merge.

The run does not go beyond the 5.6·10^24 cycles of the left end alone, because new digits near the right end live only about 3,900 cycles, so merges there keep coming and each takes about a minute.
Its use is the structure: a period of 14 cycles inside a period of 8,476 cycles. A proof could state each period as one rule.

**The same tape with exact lengths** (`c/wall.cpp`, `py/exact_merges.py`). Every run is now a whole number of full size (up to 12,000 bits), and every merge is run on the whole tape. The C++ program
asks for the rule of each exact sweep, which is derived from the machine as before. In 3,000 single sweeps, and at the ends of merges 5 to 10, every length equals that of the older, slower program.

- *How far.* 48 merges, to cycle 85,015, with 6,040 digits, in about an hour (`run`, `log`). There is no halt. Up to cycle 76,515 all 43 merges end at the same cycles as in `timers.py`.
  The next one ends at cycle 80,066; `timers.py` had 80,067 there and had marked it as unsure.
- *The period of 8,476 cycles comes back.* An older digit runs out at 58,365 and breaks it. One more full round runs from 61,964 to 70,440, until the next old digit runs out at 76,477. After that no
  full round has been seen up to 85,015: a row of digits only 56 cycles apart now runs out.
- *A simple rule for one kind of merge* (`maps`). Let a digit run out at cycle d with a run of 1 mod 4. Then every digit behind it that would run out at cycle t now runs out at **d + 4(t - d)**, and everything
  in front stays. This held in all 21 such merges after the first, for all digits behind (up to 4,633), to within 10^-9 of the time.
- *The tape is short to write down* (`stretches`). At cycle 80,066, 46 evenly spaced stretches hold 5,543 of 5,687 digits. In a stretch with spacing p, the run of digit i+1 is exactly
  4 times the run of digit i, plus p·4^i, minus 15,250,103.

**Rules for every kind of merge** (`py/timer_rules.py`, `c/timers.cpp`). Give each digit the time it has left, in cycles. Between merges all times fall at the same speed. When digit z runs out,
its run mod 4 decides what happens. The rules below leave out corrections of a few words, which are in the code and matter for the next runs mod 4.

- *Run 1 mod 4.* Digit z goes away, and every time t behind it becomes 4t.
- *Run 3 mod 4.* Digit z stalls, and everything in front of it stands still. The digits behind go on living by these same rules until digit z+1 is used up. If that took p cycles of their time, z and
  z+1 go away, the digit in front of z loses 16p/3, and every time t behind becomes 16t. So one such merge can contain others, nested several deep.
- *The digit in front is too short* (less than 16p/3 left). The stall ends when it is used up. It goes away together with z, and every time behind, that of z+1 too, becomes 16t. If the digit that went
  away was itself being used up in a stall further out, that stall goes on with the next digit in its place.
- *New digits.* The run behind the last wall grows as fast as a digit there would shrink. It is kept as a last digit with negative time.

*Checks.* On the real tape the rules give every length of every digit, new ones included, after each of the first 14 merges (cycle 26,126, 1,896 digits). They give the end of all 49 merges computed with
exact lengths. On 21,191 made-up tapes with short digits (742,544 cycles) every length was equal after every cycle; 52 more tapes stopped at a case the rules leave out: a stalled digit
whose run is exactly 3, or a stall that starts within 16 words of the end of a cycle. The first places of the tape are not covered either. The rules were found by comparing tapes. They are not proved.

*How far.* With the rules alone the 49 merges take under a second instead of an hour. The program reaches cycle 4,718,838 after 2,738 merges, with 331,817 digits, in about three minutes. It stops there because
a deeply nested merge makes some times too large for its numbers, not because the machine halts. A decision that rounding could change would also stop it, and none did. The run does not look at the
left end, where a halt would have to happen.

*Periods.* Longer periods appear one after the other: 14 cycles, 8,476 cycles (5 merges), 75,516 cycles (44 merges) and 295,196 cycles (171 merges). The last one was seen for 8.5 rounds, from cycle 2,194,124 to the
end of the run. The three shorter ones were each broken when an older digit ran out.

*A correction.* The first version of `c/wall.cpp` lost a carry that runs through a long row of W3 walls above the number of sweeps skipped. The made-up tapes showed it, and the older Python program confirmed it
in all cases tried. The merges reported above are not affected: the rules reproduce them, and the first 14 were run again with the corrected program. In 2.4 million single steps it now agrees with the Python program.

**One model for the whole tape, proved in Lean** (`lean/Counter.lean`, `Model.lean`, `Halting.lean`, `Changes.lean`, kernel only; `py/leftmodel.py`). Runs are counted in pairs of words, and three more
walls are added: U (what an overflow leaves), T (a U that received a carry) and S (what is left of a T when the digit to its right is used up).

- *Exact.* One sweep on the tape is what the function `carry` says, for every list of digits (`carry_does`). The program form was compared with the machine: 524,962 sweeps from random tapes, no difference.
- *Where it can halt.* From blank tape the machine can halt only if the list reaches a shape `Stk`: a carry arrives at an S while the digits to its right are used up as well (`halts_only_stuck`).
  The theorem does not say that `Stk` leads to a halt, and mostly it does not. An S without a run at the very end of the tape, the most common case, is not in `Stk`: there the model gives
  the next step.
- *Digits see only carries.* While the first digit has a run left, the digits behind it change as if carries were put in by hand (`iter_front`).
- *The two kinds of change.* A digit that is used up joins the W0 in front of it (`merge_w0`). In front of a W2 it stalls and takes one pair of words from the run in front every six carries, while
  nothing further left changes (`stall`).
- *When a stall is dangerous.* If the left neighbour is still a T, the stall ends at an S. This happens after every overflow that leaves a run of exactly one pair with two digits behind it, if the
  digit in front is long enough (`one_pair_stops`).

*Cases* (`py/leftmodel.py blocks`, `halts`). With one or two digits at the left end (460 cases) `Stk` is never reached before the next overflow. With three it is reached exactly when the third run is one pair and the
first run is not 0 (2,197 cases). The machine itself was run from 448 such tapes for up to 6·10^7 steps. It halted in 72 cases, all with the one-pair run third from the left end and a first run that is not
0. The other 24 tapes of that form, those with exactly one digit in front, did not halt. No tape halted with the one-pair run in fourth place or with first run 0. This fits the condition c = 16a + 11 above.
In the cases looked at, the first run is 0 after most overflows, so that a halt needs the leftmost digit to have just run out.

**The timing, proved** (`lean/Cycle.lean`, `lean/Stall.lean`, kernel only; `py/leftmodel.py cycles` tests the same formulas). Take the tape right after an overflow, with n digits behind the new one.

- *No run is used up* (`cycle`). The next overflow comes after exactly 4^(n+1) + 1 sweeps. A digit with k digits to its left has then lost exactly 4^k/2 pairs of words.
- *First kind* (`merge_cycle`). A run of r pairs, r even and not 0, is used up on the way (run 1 mod 4 in words). Its digit is gone at the next overflow and the digit behind it has one pair more. If the
  digits further left than those two take m carries before they overflow, the digits in front of r have put in 4m + 6r + 2 carries instead of 16m. After that they have one digit less to their left, so each
  loses a quarter of what it lost before. This is the factor 4.
- *Second kind* (`stall_cycle`). For odd r of at least 3 the digit stalls until the next run c is used up too. Both digits are gone at the next overflow, and the third digit is unchanged or has two pairs more. The number of
  carries is given exactly, with four cases by (r + 1)/2 mod 4. There are two digits less, which is the factor 16.
- *Any number of digits.* The theorems hold for any number of digits in front and behind. They are built from one notion, a row of digits that takes m carries and then overflows (`Sys`), so changes in
  separate places of one cycle can be put together in the same way.

These theorems start from a tape with first run 0. The most important case they leave out is a second-kind change in which the digit just to the right of the stalled one is used up during the stall. By
cycle 303,856 the timer program counts 8,891 changes: 7,229 of the first kind, 871 of the second kind as in `stall_cycle`, and 791 (9%) of the second kind that are not covered. A run of 0 or 1 pair, and a digit that
is used up next to the left end, are not covered either.

**What the left end would have to do** (`py/leftmodel.py gap`, `py/leftend.py residues`). Take the tape after an overflow and write its runs in pairs from the left end as 0, b, c, d.

- *The exact lengths.* For b from 0 to 5, c = 100 and d below 400, the dangerous shape at the left end is reached exactly when b is even and d = 16b + 13. This is the condition c = 16a + 11 from above in
  other units. By `cycle`, b loses 2 pairs and d loses 32 pairs per overflow, so d - 16b does not change while no digit runs out. It is decided long before.
- *Remainders give no easy way out.* The bad case needs d = 13 mod 32. The fifth digit of the 4.79·10^63 state has that remainder (it changed when the digit moved up a place), and the remainders of the older digits look
  mixed. Whether some rule on remainders keeps 13 away from the fourth place is not settled.
- *In an evenly spaced stretch it settles.* While the left end of the 4.79·10^63 state eats its way through one of the evenly spaced stretches, the first three runs keep the same remainders mod 64 (3, 21 and 29 words)
  through 11 merges in a row, and the gap c - 16a - 11 grows by a factor of 4 each time, from 3·10^13 to 3·10^19. For a halt it must be 0, and c must be 59 mod 64.
- *Which orders are dangerous.* By the timer rules a change multiplies the times of all digits to its right by 4 or 16 and keeps their order. So if times grow from left to right, the leftmost digit always goes
  first, the order stays, and the first and third digit never run out together. A halt needs a digit further right that would run out before an older one to its left, or a stall that shortens the older one. On the real tape the times grow from left to right almost
  everywhere: at cycle 303,856 only 321 of 21,424 neighbouring pairs are the other way round. This is an argument from the measured rules, not a proof about the machine.

Still missing: the cases left out above, and a proof that at those few places the lengths never fall on the one bad value. The pairs in the wrong order keep being made at the right end, so no end to them is in sight.

**Rough odds.** If the gap c − 16a at the left end were spread evenly, each further merge at n cycles would hit 11 with chance about 1/(64n), so about 10^-26 is left after 5.6·10^24 cycles.

## Pages

- [`pages/holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/explainer.html`](../../pages/holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/explainer.html)
- [`pages/holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/proof-status.html`](../../pages/holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/lean/check.sh
```

**No halt in the first 10^1000 steps, proved** (`lean/Fast.lean`, `lean/FarRun.lean`). `Fast.lean` has a simulator on the digit list that takes many carries at once. A digit passes on every fourth carry it gets, so the
digits behind it are run first, for a quarter as many carries, and a stall is taken in one step. The time for one overflow then depends on the number of digits and not on their size. The simulator is proved to agree with
the machine for every list of digits (`good_ev`, `runs_laps`). From blank tape:

- 500 overflows, evaluated by the kernel: no halt in the first 10^28 steps (`no_halt_1e28`, in `lean/check.sh`).
- 24,000 overflows, evaluated by compiled code (`native_decide`): no halt in the first 10^1000 steps (`no_halt_1e1000`, `lean/check_big.sh`, about 2 minutes for this file).

The second bound is slightly longer than the longest run before it (6.40·10^996 steps, `data/event_run_11053.json`), which rested on an unproved program. A bound of this kind says nothing about later steps.
