# The long run: a full Lean proof that orbit O2 halts

One evaluation of the 2-adic checker proves, in Lean, that the three machines of the vampire family's orbit O2 halt
from blank tape:

- `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---`
- `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF`
- `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA`

`Halt.lean` is the theorem (`O2.halts`). It applies `O2.halts_of_seg_all` (`../OrbitsAdic.lean`, kernel only) to
`Adic.seg … = true`, decided by `native_decide`: 22 segments of 2^35 passes from the first E-event of the first
machine, covering the halting pass 731,899,010,930 (reported by Thomas Reus, reproduced by `c/vstream.c`). Every
context the orbit visits up to that pass is in the proved table (`/mnt/project-files/vampire-adic/contexts-O2-to-halt.txt`).

## Running it

```sh
bb6-vampire-family/lean/run/run.sh smoke   # about 10 minutes: builds everything, then 2^28 passes (expects false)
bb6-vampire-family/lean/run/run.sh halt    # the long run
```

`run.sh` installs Lean 4.34.0 if needed (`scripts/setup-lean.sh`), compiles the modules to native code
(`tools/lean/check_native.sh`) and checks the file with that code loaded. The log goes to `run/<mode>.log`; success
ends with `ALL CHECKED` and the `#print axioms` line, which lists `Lean.ofReduceBool` (the `native_decide` trust)
besides the usual three.

## What the machine needs

- **Memory: about 256 GB.** The orbit's number n reaches 34 to 91 GB near the halt, and the products of a 2^35-pass
  segment need tens of GB more (estimate in `../../README.md`, "What the final run needs").
- **Time: about 4 days on one core**, in one piece (GMP under Lean is single-threaded; `native_decide` cannot be
  checkpointed). Measured here on 4 December 2026: the smoke test's 2^28 passes take 47 s with 0.8 GB peak memory;
  scaling by K log² K gives the estimate.
- Disk: a few GB for the build. Lean 4.34.0 and a C compiler; nothing else.

If the run returns false or reports `out`, the checker did not find the halt within the 22 segments; that would
contradict two independent computations and should be reported, not retried with other parameters.

## Readiness check, 8 December 2026

`run.sh smoke` on main b9fd5029, on a fresh 4-core, 15 GB container: Lean 4.34.0 installed, every module built and
compiled, `O2.smoke` checked with compiled code: **ALL CHECKED** in 14 minutes in all. The long run is ready to start;
it stays parked until a machine with about 256 GB of memory is available (log in the project files,
`vampire-halt-run/lean-smoke-20261208/`).
