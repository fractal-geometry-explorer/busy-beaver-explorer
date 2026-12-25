# 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC

bbchallenge id 99408.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 1LC | 0LD |
| C | 1RD | 0LB |
| D | 0RF | 1RE |
| E | 1RF | 0RA |
| F | 0LE | 0RC |

## Status

**25 December 2026.** The exact map is proved in Lean, together with that of the same-table holdout
[`1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB`](../1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/README.md#the-exact-map-25-december-2026): this machine is
that table started in state E. Read as a word of `s = 10`, `T = 1110` and three markers, every trip of the head from the right
end is one step of an explicit map, and the machine never halts if the map stays defined (`not_halts_E` in that folder's
`lean/Trains.lean`; the run enters the map at step 21,931). It stays defined for more than 400,000 reloads, a number of trips
with about 30,600 digits (`py/train_map.py` there). Some words of the same shape do halt, so the question stays open; the chance of
a halt is below 10^-1000 in a simple model. This replaces the observed map further down.

## Whole runs at a time (25 December 2026)

This is a second account of the exact map in the folder of the sister
([`1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB`](../1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/README.md#the-exact-map-25-december-2026), `lean/Trains.lean`), found separately. That map gives
one trip of the head per step, for any word of trains and rows. The rules here give a whole run at once, on a smaller set of words. A run `(0111)^n` is a train
of n cars `1110` read one cell later; the markers a, b, c here are `s^6 a`, `s^6 b` and `m` there; the list of runs of `01` is the list of plain
rows right of the last train. From both starting words, the first 64 stages of these rules with the head at the right end are met by the map of trains, trip by trip (`py/stack.py trains 64`;
20,853 trips here, 30,554 for the sister).

What the rules here add: the number of runs never goes down (`size_ok`), so the state is a real stack; and the second way to
fail, a stack without any marker b, which is not about short rows. What the map of trains adds: it covers words in any order, and it
proves that some of them halt (`bad_halts`).

The tape is a list of runs `(0111)^n`, each followed by a marker, and at the right end a list of runs of `01`:

    a = (01)^7 101111     b = (01)^7 1010     c = 011011          (0111)^x (01)^y 1011 (01)^b1 1011 (01)^b2 ...

Every round trip of the head turns one `0111` of the last run into `01 01` and adds one `01` at the right end. When the run is used up
(x round trips), the marker before it decides:

| marker | what happens |
|---|---|
| a | the marker goes; y + 2x + 1 becomes the first entry of the list, and the head works on the run before it, with y = 7 |
| c | the same with y + 2x and y = 1 |
| b | the marker becomes a and the head goes back to the right, over the whole list |

(when the list is empty: y + 3x + 2 at a, y + 3x at b and c). On the way back every entry of the list is halved into a new run, and the
remainder picks its marker. The first entry loses 2; then e = 2k gives the run k with marker c and takes 1 from the next entry, and e = 2k + 1 gives the
run k - 2 with marker b and takes 2 from the next one. The last entry becomes the new last run: x = k + 1, y = 2 for e = 2k + 1, and x = k - 1,
y = 3 with the list 1 for e = 2k.

So the head works on each run of the stack by the same rule as on the last one, as in the two earlier stacks of counters
([3/2](../1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---/README.md), [4/3](../1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/README.md)), but here
the levels are used up and rebuilt together, by halving.

- **Lean, kernel** (`lean/Stack.lean`): `rule_ok`, every rule for all lengths and any tape left of the levels. `size_ok`: a rule never
  makes the number of runs smaller, so the levels cannot run out as long as the head meets a marker b on its way left.
  `not_halts_of_rules`: the machine never halts if the rules always have an answer.
- **Lean, kernel** (`lean/Runs.lean`): the first stages of this machine and of its sister, 21,931 and 14,025 steps from blank tape, and
  `not_halts_blank_rules`, `not_halts_sister_rules`: each of the two never halts if the rules always have an answer from there.
- **When a rule has no answer:** no marker b is left in the whole stack, or an entry is too small to be halved (a run k below 2 where 2 is
  taken off, or an entry below 2). That does not always mean a halt: of 300 random small states without an answer, 44 halt within
  2·10^5 steps.
- **Computed** (`py/stack.py`; `run 45` follows each run for 45 seconds): 2,888 random states agree with the machine cell by cell. Followed by the rules alone, the run from blank tape goes
  through 442,712 ways back and that of the sister through 440,581, always with an answer. The stacks then have 221,205 and 220,693 levels and
  the last runs have more than 110,000 binary digits, so both go beyond 10^33,000 steps. No new run was below 7 after way back 16 (sister: 19).
- **Why it probably never halts** (heuristic): the stack grows by about one level every two ways back, a third of the markers are b, and
  from way back 100 on no way left passed more than 24 levels before it met one. Running out would need a way left past more than
  220,000 levels.

DeepMind's file for this table (see `OUTSIDE.md`) proves the machine equivalent to a pair of stacks of small tokens, one local move at a time. The
rules here are the sums of those moves over whole runs; they were found and proved separately.

**7 December 2026.** One round trip of the steady phase is now a kernel-checked rule (`lean/Rules.lean`), and the walk-back phase is described below as an observed map (`py/runs.py`). The machine is still open.

**Open.** Long runs of 4-cell and 2-cell words, converted run by run; at the end one 1011 becomes three 10 every five visits, and the runs left behind have nearly doubling lengths (991, 1981, 3966, 7939): a binary-like hierarchy, not decoded.

## What it does

The tape grows to the right. It is made of long runs of the words `1011`, `0111` (4 cells) and `10`, `01`
(2 cells), and the work happens on the last runs (`py/view.py 2e10 4000`, block view at the right end):

- In the steady phase the end of the tape is `(1011)^X (10)^Y`, and every five visits of the right end one `1011`
  becomes three `10` (X = 11,920, 11,120, 10,320, ... and Y = 45,418, 47,818, 50,218, ... between 1.6·10^10 and
  1.7·10^10 steps).
- Between steady phases whole runs are converted from one word to another, one run after the other, walking left
  (`(10)^n` into `(01)^n`, `(01)^n` into `(0111)^(n/2)`, `(0111)^n` into `(1011)^n` and so on).
- The runs left behind have lengths close to a doubling sequence: 987 or 991, 1,981 or 1,983, 3,966 or 3,970,
  7,939, while the last run is several times longer (27,050 `1011` at 1.34·10^10 steps, then 54,118 `10`).

The doubling sizes suggest a binary counter whose digits are runs, or a map that doubles a value per level, but the
phases have not been decoded into an exact map.

## Results

- `py/view.py` (with `c/blocks.c`, `c/gaps.c`) prints the views of the run quoted above; `python3 py/view.py 2e10 4000` is the block view at the right end.
- Lean (`lean/Blank.lean`): no halt in 10^7 steps; C (`tools/c/triage.c`): none in 10^9.
- No macro rule is proved yet. Next step: prove the steady conversion with symtm, list the run conversions of a walk back, and extract the map on run lengths.

## First look

Growth class **fixed/sqrt** (left: fixed, exponent 0.0; right: sqrt,
exponent 0.498). After 1,000,000,000 steps: 52,266 cells visited (14 left of the
start, 37,397 right), 29,986 ones.

- right, step 970,117,228: `1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1^4 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1 0^2 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1 0^2 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^2 0 1^2 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 `
- right, step 985,860,648: `1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1^4 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1 0^2 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1 0^2 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^2 0 1^2 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 `

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 9.91x10^830 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.02x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 11,285 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC 400
```

## Map (7 December 2026)

Read the middle of the tape as runs of `0111` (W) and `01` (w) with markers a, b, c between runs (`py/runs.py` prints this list whenever its shape changes).

- **Steady phase.** The list ends `W^X w^Y`. Each round trip of the head turns `(0111)^x (01)^y` into `(0111)^(x-1) (01)^(y+2)` and adds one `10` at the right end. Proved for every length with three middle markers: `round_trip` in `lean/Rules.lean`, 16a+16b+16c+8d+8y+174 steps.
- **Walk back.** When the W's are used up, the head walks left: each W run with marker a becomes `w^(2n+7)` and the marker becomes c, up to the first run behind a marker b. Then the walk turns and halves the runs back. The markers count like digits; the last marker goes c, b, a. Run lengths seen: 988/991, 1981/1982, 3967/3970, 4144.
- **Growth.** The last run grows about 1.5 times per walk and is then frozen as a new digit (61,627 at 9.3·10^10 steps).

Observed up to 2.9·10^11 steps (61,627 is still in place there); only the round trip is proved. No decision.

## Pages

- [`pages/holdouts/1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/explainer.html`](../../pages/holdouts/1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/explainer.html)
- [`pages/holdouts/1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/proof-status.html`](../../pages/holdouts/1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/lean/check.sh
```

`lean/Stack.lean` and `lean/Runs.lean` are written by hand; `python3 py/stack.py check 3000`, `start`, `trains 64`, `none 300` and `run 45` in this folder repeat the computations. The rules in `lean/Rules.lean` are written by `python3 holdouts/1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/py/rules.py`.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB`](../1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/README.md): rename A→E, B→F, C→A, D→B, E→D, F→C; it is this table started in state C

<!-- end of related machines -->
