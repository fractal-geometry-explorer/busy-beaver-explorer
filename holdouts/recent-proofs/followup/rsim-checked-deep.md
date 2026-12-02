# Deep bounds proved by the checked accelerated simulator (2 Dec 2026)

The accelerated runs in `holdouts/accel_runs.json` (`rleaccel_rec.py`, `rleaccel.py`, Quick_Sim) are trusted
computation. `tools/py/bbtools/rleaccel_lean.py` turns each rule of `rleaccel_rec.py` into a Lean theorem, but the run that
chains the rules (10^5 to 10^6 macro steps, counts with tens of thousands of digits) is far too long for the
kernel to replay.

The repository already has an accelerated simulator whose every move is proved: `tools/lean/TM/RSim.lean` (runs of a
word, crossing rules checked by a run of the machine, and jumps over many periods, each checked by running one period
symbolically with the counts as linear forms). Its theorem `run_ok` says that if the run accounts for N steps, the
machine makes N steps from blank tape. So far it had been used for short bounds (10^8 to 8·10^15 steps). Compiled,
it goes much deeper.

## Sweep

`tools/lean/sweep/rsim_sweep.sh 30 MACHINE...` (the run of `run_ok`, compiled, 30 s per machine) on the 128
machines with an accelerated-run claim (`rsim-checked-sweep.tsv`):

| steps reached in 30 s | machines |
|---|---|
| ≥ 10^1000 | 44 |
| 10^100 to 10^1000 | 11 |
| 10^20 to 10^100 | 14 |
| < 10^20 | 59 |

No run halted or got stuck. The furthest was `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` at 10^23774. The sweep
program proves nothing by itself. A bound becomes a theorem when a file evaluates the same run with `native_decide`.

## Bounds proved

`holdouts/rsim_deep.py MACHINE E` writes `lean/RSimRun.lean`, `lean/RSimLong.lean` (`rsim_long`: no halt in the
first 10^E steps) and `lean/check_big.sh` (the check with compiled code loaded, `tools/lean/check_native.sh`).

| machine | bound | check time |
|---|---|---|
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | 10^100000 | about 5 minutes |

The trust level is "Lean (native)": the kernel checks the proofs of every move and of `run_ok`, and compiled
code evaluates the run.
