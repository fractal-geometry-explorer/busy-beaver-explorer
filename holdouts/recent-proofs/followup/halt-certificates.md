# Lean certificates for halts found by rleaccel_rec (4 Dec 2026)

Item 24 of the 4 December plan: if an accelerator finds a halt (for example in the drain or odometer hunts), the proof
should be ready at once, with no hand work. Before this, `rleaccel_lean.py` turned every rule of `rleaccel_rec.py` into
a Lean theorem, but the run that chains the rules from blank tape to the halt was trusted Python. The halts decided
here so far (39) were all certified by machine-specific engines written by hand (for example the 5,730-line Coq file
for `1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---`).

## What was added

- `tools/lean/TM/MacroRun.lean`: a checked version of the block macro machine that `rleaccel_rec` runs. A
  configuration is the state, direction, carried cells and both sides as runs of blocks. One move is a rule jump, a
  chain step (a whole run crossed, by `cross_r` / `cross_ml`) or one block (a bounded run of the window's cells,
  `lrun`). Every move is proved (`mstep_sound`), and a halt inside a block is a halt of the machine. Rules are data:
  additive rules (`Rule`: each length changes by a constant per cycle) and affine ones (`ARule`: `x -> 27x + 274`,
  with counters). A rule is used only through its soundness statement (`RuleOK`, `ARuleOK`), proved from its
  `r<i>_iter` theorem. Before a jump, the checker recomputes the start window from the number of cycles and the
  lengths it chose, and checks that this is the configuration it has, so choosing badly can only make a jump fail.
  `runC_sound`: if the run reports a halt, the machine halts. No `sorry` and no axioms beyond Lean's standard ones.
  The run is one evaluation, either by the kernel (`decide +kernel`) or compiled (`native_decide`).
- `tools/py/bbtools/rleaccel_halt.py`: from a machine and a block setting, it does a recorded `rleaccel_rec` run to the
  halt and writes `Machine.lean`, `Rules.lean` (the rule theorems, by `rleaccel_lean.Writer`) and `Halt.lean`, which
  holds the rule data, their soundness proofs, and `theorem halts : HaltsFromBlank`. A Python twin of the Lean run
  (`mirror_run`, the same moves in the same order) counts the moves the Lean check needs. If the Lean check would
  not reach the halt, the tool reports that before Lean starts. If the run reaches the halt in at most 2·10^6 plain
  moves without any rule, the certificate uses no rules: in Lean a rule proof can take minutes, while a plain move
  costs 10 to 20 µs natively. `--exclude=I,J` leaves out rules whose proofs are too costly.

```
python3 -m bbtools.rleaccel_halt MACHINE K MAX_MACRO OUTDIR [NS] [--kernel] [--check] [--exclude=I,J] [--plain=N]
```

## Test: every known halter that rleaccel_rec reaches

None of the 39 halting holdouts is reached by `rleaccel_rec` in 20 s per setting (K = 2, 3, 2b, 3b), which is why
they needed engines of their own. As positive controls I took the 285 machines with five or six states and a halting
transition that the bbchallenge wiki names, and ran each for 6 s at K = 2, 3 and 2b. 63 halt, among them machines
that halt after about 10^197282, 10^21132 and 10^1763 steps. **All 63 now have Lean
certificates**, generated with no hand work (`halt-certificates.tsv`):

| machine | steps | checked moves (rule jumps) | Lean |
|---|---|---|---|
| `1RB---_1RC1RA_1RD0RB_1LE0RC_0LF0LD_0LB1LA` | 10^197282.7 | 100 (7) | 10 s |
| `1RB0LD_1RC0RF_1LC1LA_0LE---_1LA0RB_0RC0RE` | 10^21132.6 | 708,957 (22,153) | 13 s, rule 7 left out |
| `1RB0RF_0LB1LC_1LD0RC_1LE---_1LF0LD_1RA0LE` | 10^1763.0 | 49,620 (2,215) | 228 s |
| `1RB0LC_1LA1RC_1RA0LD_1LE1LC_1RF---_1RA1RE` | 10^119.8 | 3,714 (335) | 12 s; kernel-only 44 s |
| `1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA` (BB(5)) | 47,176,870 | 267 (12) | kernel-only 1.5 s |

The times are for `Rules.lean` plus `Halt.lean`, measured with three other checks running on a 4-core machine. The
run is evaluated by `native_decide` unless the row says kernel-only.

Two needed one change by hand, now automatic or an option:
- `1RB0LD_1RC0RF_1LC1LA_0LE---_1LA0RB_0RC0RE`: the proof of rule 7 (level 2, affine, `x1 -> 27 x1 + 274`) by
  `rleaccel_lean` ran Lean out of memory after 13 minutes. Without it (`--exclude=7`) the run takes 708,957 moves
  and checks in 11 s.
- `1RB1RA_1LC1LB_0LF1LD_1RA0LE_0RA1LC_1RE---` (10^10 steps): its 26 near-duplicate rules took more than 15 minutes
  in Lean. With no rule it is 513,934 moves, checked in 3.6 s. The tool now does this on its own when a run without
  rules halts within 2·10^6 moves.

## What is still not covered

When one of these is missing, the rule is left out and the Lean run takes plain moves through its cycles. This only
costs time, unless those cycles are where the depth comes from.

- **Residue-split rules** (halving or thirding drains, `x = m·w + r`), one-cycle **Collatz rules**, and
  **order-split rules** (option `g`, the geometric drains of item 5). A recorded run does not prove these, so a halt
  that needs them deep in the run would first need a writer for them in `rleaccel_lean`.
- **Motif tapes and `auto` / `reprobe` schedules**, which convert the tape between block sizes during a run. The
  certificate uses one fixed block setting from blank tape. For a halt found with `auto`, rerun the halt with each
  fixed setting from the schedule.
- **The cost of some rule proofs**: a long level-2 affine cycle, or many similar rules. Use `--exclude`, or rely on
  the plain-first default.
- Halts found by other engines (the odometer word engine of item 13, the C++ `rleaccel`) are not covered. A halt
  found by the C++ engine can be rerun with `rleaccel_rec` at the same K.

Tests: `tools/tests/test_rleaccel_halt.py` checks the Python twin on the BB(4) and BB(5) champions (with and without
rules, with a carried block) and compiles two certificates with the run checked by the kernel. It asserts that
`halts` depends on no `sorry` and no `native_decide` axiom.
