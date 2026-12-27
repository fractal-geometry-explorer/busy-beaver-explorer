# 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF

bbchallenge id 141594, a six-state holdout of group G05 (growth class fixed/sqrt). **Open**, and reduced in Lean
(kernel) to one question: does a sweep ever carry a power of two to the left end of the tape?

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 1LC | 1RD |
| C | 0LE | 1LA |
| D | 0RB | 1RD |
| E | --- | 0LF |
| F | 1RA | 1LF |

## What it does

**The tape.** At every turn the tape is a row of blocks of 1s, each followed by a single 0, except at one place,
the *gap*, where two 0s stand side by side; the head (state B) is on the second 0 of the gap. Write a gap
configuration `(b, ls, rs)`: `b` the block left of the gap, `ls` the blocks further left, `rs` the blocks right of
the gap (both nearest first; the first of `rs` may be empty). Beyond the leftmost block the tape is blank.

**A round** (`round_gap`, 2b + 5 steps): E erases the last 1 of `b`, F runs left over it and writes a 1 into the 0
in front of it, A and D come back to the gap, now one cell further left:

    (a, b, c)  ->  (a + 1, b - 2, c + 1)          for b >= 3  (b = 2: 8 steps, round2)

**A block.** Rounds repeat (`rounds_gap`, m rounds in m(2c + 2m + 7) steps, c the final size):
- even block 2m: it is used up, each neighbour gets m, and the gap moves on to the next block left (`even_gap`);
- odd block 2m + 1: after m rounds one 1 is left; the gap closes (`1 0 0` becomes `1 1 1`, so the right
  neighbour gets 3 more), D runs right across the tape (`drun`) and opens a new gap at the right end (`odd_gap`).

**A sweep** starts at the right end (right neighbour: the blank tape, an empty block) and goes left through even
blocks until the first odd one. Example (step 417): `3 8 6 4 |` -> `3 8 8 | 0 2` -> `3 12 | 0 4 2` -> `| 9 0 6 4 2`
(left end) -> `4 7 6 4 2 |`. Every sweep adds two 1s and keeps the number of blocks, except at the left end.

**The emergent behaviour: a carry chain.** A sweep gets far only when the blocks it meets are even, like a carry
through a binary counter. Near the right end the blocks are small and the sweep depths are periodic
(`3 1 2 5 3 1 2 6 ...`); further left the blocks are huge and their parities look irregular. Sweeps that get through
every block and reach the left end are rare: in the first 10^11 sweeps, 17 of them (at sweeps 0, 1, 5, 9, 21, 25, 37,
169, 1353, 2377, 10569, 107081, 893513, 15946569, 478635753, 9245583081, 13142925897), each 1.4 to 30 times as many
sweeps after the one before.

**Where it can halt.** E reads a 0 only (a) at a gap on an empty block (excluded by the invariant) or (b) when an odd
block closes its gap with nothing to its left: D steps into the blank and B, C, E read three blank cells. At the left
end an even block 2m gives m to a new leftmost block and the gap moves onto it, again with nothing to its left, so a
block 2^k·q (q odd) halves k times; then q >= 3 closes safely and q = 1 halts. **The machine halts iff some sweep
reaches the left end carrying a power of two.** The 17 carried values were 3, 3, 7, 9, 25, 23, 26 = 2·13,
106 = 2·53, 1292 = 4·323, 649, 7148 = 4·1787, 94000 = 16·5875, 281084 = 4·70271, 6578056 = 8·822257,
283561618 = 2·141780809, 7939115926 = 2·3969557963, 10931368378 = 2·5465684189: none a power of two.

## Status and evidence

**Lean, kernel only** (`lean/Macro.lean`): the cell rules `round`, `round2`, `dissolve`, `dblock` (written by
`bbtools.symtm.prove` or by `rfl`); the block rules `round_gap`, `rounds_gap`, `even_gap`, `odd_gap`, `drun`,
`sweep_start`; the halts `halt0` (`gap 0 ls rs`) and `halt1` (`gap 1 [] rs`); the block machine `mstep` with cost
`mcost`, `mstep_sound` (the machine follows it, step count exact) and `mstep_halt`.

**Lean, kernel only** (`lean/Reduce.lean`): `init_gap` (blank tape reaches `gap 3 [] []` in 7 steps); the invariant
`Inv` (every block nonempty except the first right of the gap) is kept (`inv_next`), so the rules cover the whole
run (`mrun_ne_stuck`); **`halts_iff`: `HaltsFromBlank ↔ ∃ n, mrun n m0 = .halt`**; `mstep_halt_iff` (under `Inv`,
halt exactly at `b = 1 ∧ ls = []`); `wall_halve`, `wall_chain`, `wall_odd` (the power-of-two reading).

**Lean, `native_decide`** (`lean/MacroRun.lean`): `macro_runs`, `blank_runs_macro`: 20,000,000 macro steps
(9,122,017 sweeps), no halt, so no halt in the first 221,196,908,934,683 steps; `runN_sound` (kernel) says the
compiled runner computes a run of the machine. Also `blank_runs_native` (10^7 steps directly, `lean/Blank.lean`).
`lean/Axioms.lean` prints the axioms.

**Computed (trusted)**: `py/macro.py check 1e8` compares the whole tape and the step count at each of the 16,429 gap
configurations of the first 10^8 steps with the block machine: all agree. `c/sweeps.c` (one sweep at a time, 128-bit
step counts; agrees with `py/macro.py` on step counts): no halt in the first 10^11 sweeps, 19,546,906,269,883,249,177,370 steps (1.95·10^22), with
the left-end visits listed above.

**Heuristic**: if the carried value v behaves like a random number of its size, a visit is fatal with chance about
log2(v)/v; with v >= 10^10 and the visits ever rarer, the chance of a halt after those sweeps is about 4·10^-9.
With the 10^60 steps of the section "The digits one by one" it is about 10^-30.

**Open**: whether a power of two ever reaches the left end. The carried value is fixed by the parities of all the
blocks, a Collatz-like dependence; no invariant excluding powers of two is visible (the values have no fixed residue
mod 3, 5 or 7).

## Same halting question as the G07 carry-wave pair (8 December 2026)

`lean/SameOrbit.lean`, kernel only: **`halts_iff_iter : HaltsFromBlank ↔ ∃ k, G07.iter k = none`**, where
`G07.iter` is the digit map of `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` and of its twin `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` (group G07), copied verbatim from their
`lean/Wave.lean` (`tools/embed/same_defs.py` checks the copies). So the three machines halt together or not at all.

The correspondence: the G07 cycle start `S0 ds` is the gap `P ds = gap 2 ([4, 6, 7, 14] ++ ds) []`; from
`P (x :: rs)` 68 macro steps reach `Wv (x + 61) rs []` (`cycle_prefix`), where `Wv a rs ps = gap (a + 1) rs
(0 :: ps ++ [14, 7, 6, 4, 2])` is the G07 wave `W a rs ps`: the block at the gap is the wave value plus one. An odd
wave value passing on is an even block passing on (`w_pass`, `wl_pass`), an even value stopping is an odd block
closing (`w_stop`, `wl_stop`), and the G07 halt at value 1 is the halt of the block 1 here (`wl_one`). The blank
tape reaches `P [26, 13, 9, 6]` after 90 macro steps (`start`), as the G07 machine reaches `S0 [26, 13, 9, 6]`.

Consequence: the G07 map's exact accelerated run (no `none` in 4.6·10^24 cycles) gives no halt here in the first
3·10^26 steps (each cycle is at least 68 macro steps). The link was found by `holdouts/EMBEDDING_SCREEN.md`: the
tables are 6 to 8 transitions apart up to renaming, so no table comparison had linked them.

## The digits one by one (27 December 2026)

This is about the carry-wave map of the section on the same halting question: its digits are this machine's blocks, and
a wave of size a is a block of a + 1 at the gap.

A digit does not see what is to its left. So it can be run alone on the list of waves it gets from the digit to its right:

    digit d, wave of size c:  a = d + c
      a odd:  the digit becomes a/2 + 1, and a wave goes on
      a even: the digit becomes a/2 + 3, and the wave stops
      either way the next digit is owed a/2 (rounded down); a wave that goes on carries all that is owed

The first digit gets the same wave (61) for ever. When a digit gets a list that is periodic from some place on, it does again
the same after a few periods (1, 2, 4 or 5 of them in every case seen), so what it lets through is periodic from some place on
too. One finite computation thus settles a digit **for all time**, and then the next one can be done. A digit that is still
missing at the left end is a digit 0, and the machine halts exactly when the first wave to reach such a digit has size 1.

**In Lean (kernel):** [`tools/lean/TM/CarryWave.lean`](../../tools/lean/TM/CarryWave.lean) proves all this for every machine
that follows the digit map (`pushes_cons`, `level`, `firstArrivals_sound`, `Model.halts_iff`), and `lean/CarryLink.lean` applies it here:

- `halts_iff_first`: the machine halts iff at some digit the first wave has size 1;
- `kernel_lasts`: the first 26 digits settled by the kernel alone, no halt in the first 2^61 steps.

**No halt in the first 10^60 steps** (`long_run` in `lean/CarryLong.lean`, `native_decide`, `lean/check_long.sh`, about
5 minutes): the first 70 digits are settled for all time, and the digits above are run on the beginning of what the 70th
lets through, until the 97th gets its first wave, of size at least 2^101. A wave of size a costs more than (a/2 - 1)^2 steps.

The same in C++ with the lengths of the lists: [`cpp/cascade.cpp`](../1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/cpp/cascade.cpp). In a minute it gets to the 99th digit.

**What it says about halting.** The period of the lists grows by about a quarter per digit on average, but not steadily:
it falls by half when a digit repeats after one period, and is 14,425,027 waves at the 70th digit. If it ever came down to
a period in which every wave stops, no wave would leave that digit again and the machine would provably never halt. With
periods this long there is no reason to expect that. The first waves have 5 to 102 bits so far, about one bit more per
digit, and at most 5 ones at the end. If their low bits are coin flips, the chance of a halt later on is about 10^-30.

## The same result in Coq (8 December 2026)

`coq/Eqv_CarryWave.v` (tm1, tm2) and `coq/Eqv_CarryWave3.v` (tm3) prove the three-machine result again in Coq, on busycoq (branch `BB6` of
[ccz181078/busycoq](https://github.com/ccz181078/busycoq), Coq 8.20.1):

    Theorem CarryWave.halts1_iff : halts tm1 c0 <-> iter_halts next [26; 13; 9; 6].   (* tm1 = 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF *)
    Theorem CarryWave.halts2_iff : halts tm2 c0 <-> iter_halts next [26; 13; 9; 6].   (* tm2 = 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF *)
    Theorem CarryWave3.halts3_iff : halts tm3 c0 <-> iter_halts next [26; 13; 9; 6].   (* tm3 = this machine *)
    Theorem CarryWave.eqv12 : halts tm1 c0 <-> halts tm2 c0.
    Theorem CarryWave3.eqv13 : halts tm1 c0 <-> halts tm3 c0.

`Print Assumptions` says both `eqv` theorems are closed under the global context. `next` is the G07 digit map
(`wave`, `waveL`, `next` of `Wave.lean`; `waveL` carries explicit fuel, and `waveL_fuel` shows any fuel above `a`
gives the same answer). The file is a separate proof, not a translation of the Lean files: each machine's step rules
are proved for all parameters by busycoq's `execute_with_shift_rule`, the zigzags (tm1, tm2), the rounds at the gap
(tm3) and the runs back to the right end by induction, and one section (`Sim`) composes five rules (cycle, odd wave,
even wave, left end, halt at value 1) into `halts_iff` of busycoq's `TM.v` for any machine that has them. Here the
wave of value `a` is the gap at a block of `a + 1` ones (`W3`), as in `SameOrbit.lean`. The three runs from blank
tape to the first cycle start (6,517, 6,053 and 7,741 steps) are evaluated with `vm_compute`; the three cycles
(5,369, 5,009 and 6,300 steps, with the next digit and the rest of the tape as variables) by `execute`.

Build: `sh coq/build.sh /path/to/busycoq` (copies both files into `verify/`, builds the core they need, compiles them;
about 5 + 3 minutes with Coq 8.20.1, almost all in the cycle lemmas; `coqchk` accepts both). The proof is split in
two so it can go upstream as two pull requests: `Eqv_CarryWave.v` holds the shared map, the `Sim` section and tm1, tm2;
`Eqv_CarryWave3.v` imports it and adds tm3. Both were submitted upstream as busycoq pull requests #139 (`Eqv_CarryWave.v`) and #140 (`Eqv_CarryWave3.v`,
needs #139) on 8 December 2026. On 9 December the maintainer merged a shorter version into busycoq BB6 instead:
[`verify/Eqv_CarryWaveShort.v`](https://github.com/ccz181078/busycoq/blob/BB6/verify/Eqv_CarryWaveShort.v) (commit [20f5933](https://github.com/ccz181078/busycoq/commit/20f59334d93f682ee02771ae2605949a3a9b5372)), one 166-line file with one
frame map and one set of step lemmas indexed by the machine (`CarryWave.eqv12`, `CarryWave.eqv13`).

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/lean/check.sh   # about 1 minute
python3 holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/py/macro.py check 1e8     # block machine vs machine
python3 holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/py/macro.py walls 1e6     # left-end visits
python3 holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/py/macro.py run 20000000  # the number in MacroRun.lean
gcc -O2 -o sweeps holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/c/sweeps.c && ./sweeps 100000000000   # ~25 min
```

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine and bounded runs (generated) |
| `lean/Macro.lean` | blocks, the gap, the rules, the block machine `mstep` and its soundness |
| `lean/Reduce.lean` | the invariant, `halts_iff`, the power-of-two characterization |
| `lean/MacroRun.lean` | the block machine run 2·10^7 macro steps with `native_decide` |
| `lean/Axioms.lean` | the axioms of the main theorems |
| `coq/Eqv_CarryWave.v`, `coq/Eqv_CarryWave3.v`, `coq/build.sh` | the three-machine result in Coq on busycoq |
| `py/macro.py` | the block machine in Python, checked against the machine; left-end visits |
| `c/sweeps.c` | the block machine in C, one sweep at a time, for 10^11 sweeps |

## Pages

- [`pages/holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/explainer.html`](../../pages/holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/explainer.html)
- [`pages/holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/proof-status.html`](../../pages/holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/proof-status.html)

## For later

A proof of non-halting needs a reason why the value a sweep carries to the left end is never a power of two. The
next step would be to study the sweeps that reach the left end as a map of their own: the blocks just after such a
visit are `x, x+3, 2x+1, 4x+2, ...` (the halvings), and the next visit depends on how the parities of the large blocks
evolve under repeated half-splits; a formula or a 2-adic invariant for that map would settle the machine.

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 6, runs from blank tape without a halt to 6.35·10^16 machine steps (exact; tape:
376,537,662 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(6,275,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF 6 1000000000000000 run.ck 300`.
