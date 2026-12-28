# 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---

bbchallenge id 101586. One of the six-state holdouts whose halting from blank tape is open. Family: **alternating stretch cut by marker 1s**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1RC | 0RF |
| C | 1LA | 0LD |
| D | 0LE | 0RA |
| E | 0RB | 1LD |
| F | 0LA | --- |

## Status

Open. Lean: only the generated files (halting configurations; no halt in 10^4 steps by the kernel, 10^7 by
`native_decide`). C: no halt in 10^9 steps.

## It runs a well-studied table from another state (26 December 2026)

**The machine halts from blank tape if and only if the table of `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` halts from blank tape started in
state B** (Lean, kernel: `m2_halts_iff` in [`bb6-holdout/lean/BB6/Starts.lean`](../../bb6-holdout/lean/BB6/Starts.lean)). Where that table writes a 1 and turns, this machine leaves a 0 and puts the 1 back with two extra steps. Otherwise the two runs go step for step, in the mirror.

That machine has its own folder, [`bb6-holdout/`](../../bb6-holdout/README.md), and almost everything there is about the table,
not about its start:

- **The rule.** The tape is stripes `1010...` with a few marks in them: a gap `000`, markers `11`, walls `00` and blocks `111`.
  The gap travels right once per round and halves the distance to the next marker. All the rules are Lean theorems. This is the
  halving and merging of blocks described on this page.
- **Clean tapes.** Again and again the tape is one gap and one marker at the end, so one number, the width W. From blank tape this machine is
  there first with W = 8, at step 27.
- **What a halt needs** (Lean, kernel: `m2_halt_clean`, `bb6-holdout/lean/thm/OtherStarts.lean`): the run first reaches a clean tape with
  W at least 65,540, W = 2 mod 6, and W/2 in one of the classes that the tree of `bb6-holdout` leaves open at every depth, and
  halts from there. At 36 binary digits those classes are 2.9 in 100,000 of all W/2 (evaluated there for W from 2^20 on).
- **No halt in the first 5*10^36 steps** (Lean, `native_decide`: `m2_no_halt_far`, `bb6-holdout/lean/thm/StartStepsFar.lean`; 27 December
  2026): every clean tape from width 512 to 2^45 leads to a wider one at most 1000 cells wider, and a clean tape of width W costs at
  least about 3W²/8 steps. By the kernel alone 7·10^12 steps (width 2^18, `m2_no_halt_kernel`).
- **No halt before the tape is 2^65 cells wide, about 10^57 steps** (trusted computation): the exhaustive check of `bb6-holdout` took every
  clean tape below 2^65 to a wider one without a halt, whichever run it belongs to. The number of steps is an estimate, 0.0224 W^3.
- **Its own run followed by the rule** (trusted): no halt to W = 274,877,906,948 (2^38, about 5·10^32 steps), 15,152,774,812 clean
  tapes, 77,075,018,636 rounds. Against the plain machine, every round start agrees in 10^10 steps.

**Three machines, three runs that never meet.** The table started in state A is `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` itself, in state B it is
`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`, in state C it is `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`. The number of 1s plus a weight for the state
never changes mod 3, and it differs for the three starts, so no tape of one run ever occurs in another, not even shifted
(`starts_never_meet`). The widths of clean tapes are 4, 2 and 0 mod 6. So these are three separate halting questions about one
rule, and a proof that no clean tape leads to a halt would settle all three.

**Odds.** The estimate for the partner is about 10^-32 or less for a halt beyond 2^59, and nothing in it depends on the start, so it is
taken over here. It rests on measured frequencies, not on a proof.

```sh
bb6-holdout/lean/check_starts.sh                       # Lean, about a minute (LEAN=, LEANLIB= as in check.sh)
bb6-holdout/lean/check_steps.sh --far                  # Lean, 5*10^36 steps, about 40 minutes (without --far: 10^29, 5 minutes)
cd bb6-holdout/blankrun && gcc -O3 -march=native -o cells cells.c && ./cells 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA--- D -1 8 10000000000
gcc -O3 -march=native -o three three.c && ./three 274877906944 B     # about half an hour
```

## What it does

The tape is an alternating stretch `(10)^n` with one or two marker 1s cutting it into near-equal pieces:
`1 (10)^1776`, `1 (10)^890 1 (10)^888`, `1 (10)^665 1 (10)^662 1 (10)^441` at right-end switches near 10^9.

Halting: F on a 1, entered only from B on a 1 moving right: a halt is exactly `B>1 1`.

Growth: 1,477 side switches in 10^9 steps; after 5·10^8 they are ≈ 0.129·w² steps apart and add ≈ 2.4 cells each, so
width ~ t^(1/3) (fitted 0.337; 3,558 cells). `py/shape.py` and `py/switches.py` print all of this from a `tmrun ... records` log.

## Later

1. Find the rule that maps one side switch to the next (sizes of the runs), as was done for the hole-wandering
   machines of this group (e.g. `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA`), and prove its pieces with `bbtools.symtm`.
2. Show that the halting pattern can never arise from the shapes seen.

## First look

Growth class **power/power** (left: power, exponent 0.336; right: power,
exponent 0.335). After 1,000,000,000 steps: 3,559 cells visited (1,271 left of the
start, 1,624 right), 1,781 ones.

- left, step 973,511,507: `A>0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- left, step 991,833,867: `D>0 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- right, step 966,382,261: `1^2 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 985,702,735: `1^2 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `

## Pages

- [`pages/holdouts/1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---/explainer.html`](../../pages/holdouts/1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---/explainer.html)
- [`pages/holdouts/1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---/proof-status.html`](../../pages/holdouts/1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---/lean/check.sh
gcc -O2 -o /tmp/tmrun tools/c/tmrun.c && /tmp/tmrun 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA--- 1000000000 records 100000 > /tmp/rec.txt
python3 holdouts/1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---/py/shape.py /tmp/rec.txt a=10
python3 holdouts/1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---/py/switches.py /tmp/rec.txt a=10
```

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 6, runs from blank tape without a halt to 2.29·10^14 machine steps (exact; tape:
218,088 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(17,500,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA--- 6 1000000000000000 run.ck 300`.

## Sweep transducers (23 December 2026)

The run as two sweep transducers, as for `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`: one move reads one cell ahead
with a window of at most two cells behind. From blank tape 12 (direction, state, window) triples occur, with 23
moves. **Lean, kernel** (`lean/Sweeps.lean`, `halts_iff`, generated by `tools/sweep-transducer/sweeps.py`): the
machine halts from blank tape if and only if the frame map reaches a right sweep in state F onto a 1. **Trusted**: the run-length form of the
transducers agrees with direct simulation after every move to 3 * 10^6 steps (`sweeps.py MACHINE check 3000000`);
1,429,824 turns in 10^9 steps. This restates the halting question; it does not decide it.

