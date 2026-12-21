# counters-a (bounded-digit counters): results, 4 December 2026

Worker for the family "counters-a" of the thread "Simulate other stack-reduced families". No machine was decided:
no halt was found and no non-halting argument was closed. Depths were pushed 10^3 to 10^8 times past the previous
trusted bounds on five machines. Two quantitative leads came out: the zone-collapse schedules of the twins, and the
single never-approached halt door of the mirror pair.

## What DeepMind's reduction gives here

For all eight machines the PR 58 `HasStackReduction` file proves **closure only**: each configuration of the family
reaches another one or the halt. Its rules (`mode_*_closed`, `step_*`) move one block or one token at a time. The
named "sweep", "peel" and "drain" lemmas (`cl0_mod4_step`, `step_AB_ER_peel2_loop`, `rule_BR_add_four_*`,
`odd_cascade_B1`, ...) are the run crossings that any run-length simulator already accelerates. So **T, made
executable, is the machine at block level**. As the accelerated simulator of T I used an exact block macro simulator:
`c/msim_ca.c`, a copy of the proved-exact `msim.c` of `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` with four
additions:
- a settable run capacity (`MSIM_CAP`);
- "CAP after N steps, no halt" on overflow;
- a quiet output mode (`MSIM_QUIET`);
- printing of small tapes (`MSIM_SMALL`).

In each block it crosses runs of equal blocks in one go, and it counts every step. In three files the reduction holds
more than the moves: the mirror files have the invariants `Inv189` / `Inv419` (below), and the cascade and walker files
are the cascade and walker maps that this project already has in Lean.

Validation: `py/check_msim_ca.py check 1e10` runs both simulators and compares state, head position and whole tape:
- after about 10^10 steps for the 4 machines simulated with blocks of 8 (twins and mirrors);
- after 10,000,149,828 steps for the d <= 3 machine with blocks of 7 (`checkone`);
- after 10^9 for all of them as well.

All agree.

## Per machine

| machine | T (DeepMind modes) | depth now (trusted) | previous trusted bound | verdict / lead |
|---|---|---|---|---|
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | 6 modes AB/AR/BB/BR/CB/ER plus an `MItem` list read by a 2-state DFA; the halt is DL with an empty left stack | **3.43·10^18** (24 min, 24.5M runs at the end) | 1.04·10^10 (rleaccel_auto) | open; the zone collapses at widths ×2.400 (below) |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` | same as its twin | **1.04·10^18** (2^25-run capacity hit by a non-compressing sweep) | 1.03·10^11 | open; the zone collapses at widths ×2.671 |
| `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` | CL0/B00/C10; left 1-blocks with a single-0 separator, right 1-blocks with 1-3 zeros (`b % 3`); `cl0_mod4_step` peels 4 and pushes `1000` | **6.92·10^15** (24 min) | 1.77·10^10 | open; one door, never approached (below) |
| `1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB` | mirror image of the row above (BR0/E00/B10, `Inv419`): the same table started in state E | **7.58·10^15** (24 min) | 1.10·10^10 | open; same door picture |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | BL/BR/AR_0/CL/DL plus token lists, digits <= 3 | **3.23·10^12** (stopped by hand; 284k runs) | 10^9 | open; the soup compresses poorly (one macro step per about 25 steps) |
| `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` | F/B1/B0 over `00` separators = the cascade map already proved here (`halts_iff`) | unchanged (6·10^10 map steps) | — | open; **no N3 shield**: carries past the end are equidistributed mod 3, 5 and 7, and their 2-adic valuations are geometric |
| `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` | A/B/C/E, mixed separators (1, 2) | unchanged (5.30·10^19, `deep.py`) | — | not re-run in this pass |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | A/B/BR/C/E, mod-4 BR peels, `cfg_Halt_E` = the walker/carry model already here | unchanged (10^82 native, 6.87·10^934 trusted) | — | Collatz-like (5/4 map); not re-run |

### Twins: the zone collapses
In the run of `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF`, the irregular zone behind `(10101001)^n` grows with the tape,
then collapses to a few hundred blocks. Collapses, by left width in 8-cell blocks:

    14k 34k 82k 200k 484k 1.162M 2.788M 6.696M 16.07M 38.57M 92.57M      (steps 3.3e10 ... 1.46e18)

The ratios settle at **2.400** (2.401, 2.399, 2.402, 2.400, 2.400, 2.400). Exact n at the collapses: 484,283,
1,162,624, 2,790,170 and 6,696,526. The zone after collapse k and the zone after collapse k+2 share their first 10-12
blocks and then differ, so this is **not** a translated cycle of the whole tape. The tapes at the collapses are in
`work/twin1_collapses.txt`.

For `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` the collapses come at 4k, 10k, 30k, 82k, 218k, 586k, 1.568M, 4.188M,
11.19M, 29.89M and 79.83M blocks (steps 2.5e9 ... 1.04e18), with ratios settling at **2.671**.

Lead: derive the collapse-to-collapse round as a rule on (n, zone). If the round is affine in n with a bounded zone
class, that gives N1. If a round can bring D onto a 0, that gives H1.

### Mirrors: one door, never approached
DeepMind's file for `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` proves, in Lean, an invariant `Inv189`:
- the left stack is nonempty in CL0 and B00;
- in C10 the left stack is nonempty or R starts with `(0,1)`.

`Inv189` holds from blank tape (`init_reaches_inv189`), and every step keeps it except one family, which halts: C10
with `R = (0,b), p, ...` and `b % 3 = 0` (`mode_C10_zero_s0_cons_halts`). On the tape that is `C>0 1 0 1`, which halts
in 4 steps. The file also exhibits halting configurations inside `Inv189`, so `Inv189` alone is not a proof.

Counted in 2·10^9 steps (`c/near.c`), C reads 0 with next cells:

| next cells | count |
|---|---|
| `100` | 43,480,048 |
| `110` | 33 |
| `000` | 23,370 |
| `010` | 23,503 |
| `101` (the halt) | 0 |
| `111` | 0 |

The mirror sibling (door `1 0 1 <B 0`) gives the same picture: 43,480,605 / 52 / 23,542 / 23,738 / 0 / 0.

**Lead: a closed tape language (N2/N3) showing that the cell after `C>0 1 0` is always 0 would decide both
machines.** The tape is words `P = 0011`, `Q = 0001`, with rare `0010 1` / `0011 1` defects, and the head returns to
the left end rarely. Left-end visits seen at steps ..., 22,969,011; 86,874,709; 1,594,567,115.

## Files (repo `/home/user/bbe`, mirrored under `holdouts/` here)
- New: `holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/c/msim_ca.c`, `.../c/near.c`, `.../py/check_msim_ca.py`
  (shared by the five simulated machines; `deep MACHINE STEPS CAP`, `check`, `checkone`).
- New: `holdouts/1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---/c/carry_residues.c`.
- Changed: `status.json` and `README.md` (new section "Counters-a pass") of the four msim machines, the d <= 3
  machine and the cascade machine. Added claims at the levels `trusted` (the runs) and `heuristic` (collapses, door
  counts, residue screen). The verdicts got one added sentence each; all are still open.
- No Lean files were changed, and no Lean fact was added: nothing new is in kernel or native form, so `check.sh` is
  untouched.
- Raw run logs: `work/` (twin1/twin2/m1/m2/d3 progress lines, collapse tapes).
- No longrun jobs were registered.

## Open questions
1. Twins: what one collapse round does. Why 12/5 for one twin and about 2.671 for the other?
2. Mirrors: the closed language behind "never `C>0 1 0 1`". DeepMind's `SafeC10_189` is exactly the predicate on R
   that needs a closed extension.
3. d <= 3: a token-level simulator for the soup. msim with blocks of 7 gains only about 25x over direct simulation.
4. Cascade and walker: Collatz-like, with no small-modulus shield. Only longer runs remain, for example the cascade
   map to 10^12 (a few hours, a longrun candidate).
