# 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF

bbchallenge id 139327. One of the six-state holdouts whose halting from blank tape is open. Its run looks chaotic on a tape that grows roughly logarithmically.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RD |
| B | 1LC | --- |
| C | 1RF | 0LD |
| D | 0RE | 1LC |
| E | 1RA | 1RF |
| F | 1RE | 0LF |

## Status

Open. Decoded (9 December 2026, see "Decode"): a two-stack token machine, with `halts_iff` in Lean reducing the
question to the token map. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in 10,000,000 by `native_decide`. C (`tools/c/tmrun.c`): no halt in 10,000,000,000 steps; the token map (`c/macro.c`): no halt in 10^12 steps. Lean, `native_decide` through a proved two-stack loop: no halt in 10^13 steps (`BB6e.FromD.blank_runs_1e13`, [`StacksRunD.lean`](../../bb6-1RB0LF_1RC0LB/lean/StacksRunD.lean), in the folder of the same table started in another state).

## What it does

The tape is a sequence of the words <code>110</code> and <code>1111</code> in no visible order (with an occasional stray 0 or 1), and the run keeps rewriting it. It grows mainly at the right end, by about 100 cells per tenfold increase in time.

- **Growth.** Cells visited: 218 (10^6), 292 (10^7), 405 (10^8), 491 (10^9), 652 (10^10) steps.
- **Halting.** Only B1 halts; B is entered only from A0 (`1RB`), 3,447,235 times in 10^8 steps, always onto a 0.
- **No structure found.** `bbtools.macro` with blocks of 3 / 6 cells needs one macro step per ~3 / ~6-7 steps
  over 10^7 steps; `bbtools.cycles` (k = 4) finds no linear cycle in 10^7 steps; CTL windows up to 8 cells do not close (group scan).

## Later

- Find an invariant of the token map that keeps the parity structure (see "Decode"): it must exclude a zero run
  ≡ 0 (mod 4) next to a gap; token k-gram searches up to windows of 3 do not close.

## Decode (9 December 2026)

**In one line.** The machine is a two-stack token machine: left of the head the tape is a stack of solid blocks
`1^a` (separated by single 0s), right of the head a stack of zero runs between single 1s; the head converts one block
at a time between the two forms, and its position does an irregular walk whose extremes grow logarithmically. A halt
needs a **parity defect** (an odd zero run of length 3 in the wrong place); the dynamics preserve parity except at
rare events, and no defect has appeared in 10^12 steps.

### The representation

At every moment the tape is

    0^inf  1^L[k] 0 ... 0 1^L[1] 0 1^L[0] 0 1^cb  <head>  0^R[0] 1 0^R[1] 1 0^R[2] 1 ...  (0^inf)

`L` = closed solid blocks (nearest first), `cb` = the active block next to the head, `R` = the zero runs between
consecutive 1s (nearest first; the last run is infinite). A block `1^(2k)` and a *group* `1 0 1 0 ... 1` of `k` ones
followed by two 0s are the same block in two encodings: C/D sweeping left turn `11` into `10`, E/F (and E/A/D at a
separator) sweeping right turn them back, two cells further right.

The head is in one of four phases: `LS m` (C on the last of `m+1` ones with a 1 on its right: a left sweep starts),
`Fs cb` / `Ds cb` / `Es cb` (F, D or E at the start of the run `R[0]`, with `cb` ones behind).

### The rules (`lean/Frame.lean`, `next`; each case is a theorem of `lean/Macro.lean`)

| phase | condition | result | steps |
|---|---|---|---|
| `LS 0` | | `Ds 2` | 4 |
| `LS (2k+2)` (n = 2k+3 ones, odd) | | push `2` on `L`; `Fs (2k+1)` | 4k+8 |
| `LS (2k+1)` (n = 2k+2 ones, even) | `a, b` = top two blocks of `L` (0 if absent) | pop `a, b`; `R := a, 1^k, R`; `LS (b+2)` | 2k+a+9 |
| `Fs cb` | `R[0] = 1` | `Fs (cb+2)` | 2 |
| | `R[0] = 2` | `Ds (cb+3)` | 3 |
| | `R[0] = 3` | **halt** (B reads 1) | 3 |
| | `R[0] = z+4` or end | `R[0] := z`; `LS (cb+2)` | 4 |
| | `R[0] = 0` (F on a 1) | F erases the active block and the 1, then fills the separator: pop `L[0]`; `Es (L[0]+1)`; the runs `R[0], R[1]` become one run `cb+1+R[1]` | cb+2 |
| `Ds cb` | `R[0] = 0` | drop `R[0]`; `LS (cb-1)` (if cb = 0: pop `L[0]`, `Fs (L[0]+1)`, `R` unchanged) | 1 (2) |
| | `R[0] = z+1` or end | push `cb` on `L`; `Es 0`, `R[0] := z` | 1 |
| `Es cb` | `R[0] = 0` | `Fs (cb+1)` | 1 |
| | `R[0] = 1` | `Ds (cb+2)` | 2 |
| | `R[0] = 2` | **halt** (B reads 1) | 2 |
| | `R[0] = z+3` or end | `R[0] := z`; `LS (cb+1)` | 3 |

The run from blank tape is `LS 0` with both stacks empty after 2 steps.

### What the run does

Almost every event is one of three: an odd left sweep (`LS` odd: push a `2`, then F scans right through the groups,
each becoming a solid block again, until a run of 4 or more), F eating 4 cells of that run (`Fs`, `z+4`), and an even
left sweep (`LS` even: the two blocks below the head are popped, the lower one becomes the new active block and the
upper one becomes a zero run on the right). In 10^12 steps:

| event | count |
|---|---|
| left sweeps (= entries into B; D1 never occurs) | 34,483,131,307 |
| `LS` odd / `LS` even / `Fs` on a run of 4 or more | 17,241,566,123 / 17,241,565,183 / 17,241,565,166 |
| F on a 1 (erasing the active block) | 940 |
| `Es` on a run of 3 or more | 958 |
| `Ds` on a run of 2 or more | 24 |

Tape span (first to last 1): 218, 292, 405, 491, 652, 770, 880 cells at 10^6, ..., 10^12 steps: about 110 cells per
tenfold, so the head reaches a new end only after exponentially long walks.

### Why it has not halted: parity

The map halts only at `Fs` on a run of exactly 3 or `Es` on a run of exactly 2. Every rule keeps the following
**parity structure**: all closed blocks are even, every zero run is 0, 1 or even, `cb` is odd in `Fs` and even in `Ds`.
Under it neither halting case can occur. The only rule that can break it is F erasing (`R[0] = 0`): it is safe when
the run after the 0 is a 1 (`R[1] = 1`, then `cb+1+R[1]` is odd), and so far it always is (940 of 940, or the end of
the tape). A run 0 next to an even run would need a run that is ≡ 0 mod 4 next to a gap (it shrinks by 4 to 0), which
comes only from two coincidences: F erasing with `cb ≡ 1 (mod 4)` (16 times in 10^12 steps) where the group after the
0 has exactly two 1s (1.1% of comparable events), or `Ds` on a finite run with `cb ≡ 0 (mod 4)` (0 of 13).

How fragile the parity is (`py/perturb.py`, token model, 10^8 steps after the change): one zero run made odd halts in
39 of 40 samples (median about 5,000 steps); one closed block changed by 2 (mod 4 only) halts in 0 of 40; a run ≡ 0
(mod 4) put next to a gap halts in 10 of 65.

### What Lean proves (kernel, no `native_decide`)

* `lean/Macro.lean`: every rule above for all lengths and all surrounding tapes (`ls_one`, `ls_odd`, `ls_even`,
  `fs_ones`, `fs_two`, `fs_three`, `fs_four`, `fs_zero`, `ds_zero`, `ds_pos`, `e_one`, `es_one`, `es_two`, `es_three`).
* `lean/Frame.lean`: the token map `next` on `MS` (phase, `L`, `R`), `next_sound` (each value is at least one machine
  step, `none` only at a halt), **`halts_iff : HaltsFromBlank ↔ ∃ n, orbit next start n = none`**, and
  `next_none_iff` (the orbit stops exactly at `Fs _` on `3 :: _` or `Es _` on `2 :: _`).
* `lean/Orbit.lean`: `orbit_runs`, the first 156,314 steps of the orbit do not stop (by `rfl`; 1,000,009 machine steps
  by `py/frame.py`).

### Computed

* `py/macro.py` and `c/macro.c` iterate the map (`c/macro.c` does 10^12 steps in about 6 minutes);
  `./macro check 10000000000 100000` runs the direct simulator alongside: all 344,807,580 left sweeps agree in step
  count, and 3,448 whole-tape comparisons agree. `py/frame.py` is the Lean `next` in Python and agrees with
  `macro.py` at every left sweep to 10^7 steps.
* No halt in 10^12 steps (`./macro run 1000000000000`).

### What is open

Whether the parity structure can ever break. A proof of non-halting needs an invariant that excludes a run ≡ 0
(mod 4) next to a gap (or shows the two coincidences above never happen); k-gram closed-set searches over the tokens
(`py/cps.py`, `py/cps2.py`: numbers exact below 12 and mod 8 above, windows up to 3 tokens) do not close. A halt needs
one of the coincidences and then a few thousand steps; the random model puts it near 0.01 to 0.02 per tenfold of time,
far beyond reach.

## First look

Growth class **fixed/power** (left: fixed, exponent 0.13; right: power,
exponent 0.138). After 1,000,000,000 steps: 492 cells visited (46 left of the
start, 437 right), 245 ones.

- right, step 547,946,068: `0 1^2 0 1^2 0 1^6 0 1^2 0 1^2 0 1^22 0 1^10 0 1^2 0 1^6 0 1^10 0 1^6 0 1^18 0 1^10 0 1^14 0 1^6 0 1^6 0 1^10 0 1^10 0 1^6 0 1^6 0 1^10 0 1^10 0 1^2 0 1^2 0 1^2 0 1^10 0 1^6 0 1^10 0 1^2 0 1^2 0 1^6 0 1^54 0 1^22 0 1^6 0 1^34 0 1^10 0 1^14 0 1^6 0 1^30 0 1^4 0 1^6 0 1^10 0 1^27 F>0`
- right, step 588,948,032: `0 1^2 0 1^2 0 1^2 0 1^6 0 1^2 0 1^10 0 1^6 0 1^10 0 1^2 0 1^22 0 1^10 0 1^6 0 1^14 0 1^2 0 1^10 0 1^18 0 1^2 0 1^2 0 1^6 0 1^18 0 1^10 0 1^2 0 1^2 0 1^10 0 1^6 0 1^6 0 1^10 0 1^2 0 1^26 0 1^22 0 1^2 0 1^18 0 1^10 0 1^10 0 1^10 0 1^22 0 1^46 0 1^6 0 1^26 0 1^2 0 1^10 0 1^8 0 1^27 F>0`

## One table, two starts (25 December 2026)

Started in state F (not A), this machine's table follows the run of [`1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE`](../1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/README.md), except for a few extra steps where the tables differ. This is an observation: no exception in 10^8 steps, no proof.

So rules proved for one run can be reused for the other. The two starts differ, and the runs did not meet in 5·10^8 steps, so this does not
tie the two halting questions. All pairs of this kind: [`two-starts`](../two-starts/README.md).

## Pages

- [`pages/holdouts/1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/explainer.html`](../../pages/holdouts/1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/explainer.html)
- [`pages/holdouts/1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/proof-status.html`](../../pages/holdouts/1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/lean/check.sh
cd holdouts/1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/c && gcc -O2 -o macro macro.c && ./macro check 10000000000 100000 && ./macro run 1000000000000
```

## The token map for `1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA` (`lean/Sibling.lean`, 18 December 2026)

That machine (id 108051, [`bb6-1RB0LF_1RC0LB`](../../bb6-1RB0LF_1RC0LB/README.md)) is this table started in state C.
One step from blank tape in C is the token state `Fs 1 [] []`, and `next_sound` holds for every token state, so
`H108051.halts_iff`: it halts from blank tape iff the orbit of `next` from `Fs 1 [] []` stops (kernel only). The two
orbits share no token state in their first 2,000,000 steps; the token orbit from `Fs 1 [] []` matches direct
simulation of that machine at all 467,014 token states of its first 3·10^6 steps.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA`](../../bb6-1RB0LF_1RC0LB/README.md): rename A→D, B→E, C→A, D→F, E→C, F→B; it is this table started in state C

<!-- end of related machines -->
