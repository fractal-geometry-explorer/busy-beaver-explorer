# blockjump: the block-cycle accelerator for any two-symbol machine

An exact accelerated simulator that needs no description of the machine's words. It was written for
`holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/py/blockjump` (where its method is explained in full: a hub
window, two sides cut into blocks, every block's run under the periodic stream of visits it receives, every assumed
return state checked one level further out, a jump stopping before the first unchecked visit). This copy takes the
machine as a parameter; the algorithm is unchanged.

```sh
python3 run.py MACHINE TMAX log.txt [START] [--wall SECONDS] [--watch E1,D0]
python3 sweep.py machines.txt out.json --wall 120 --hard 200 [--shard i/n]   # many machines; also a longrun job
python3 validate.py out.json                                                  # recorded tapes vs plain C simulation
```

- `--watch`: transitions logged as near misses (an `E1` line per occurrence, with context). Default: every
  transition into a state that has a halting slot.
- Log lines: `R` a direct round of 200,000 steps begins; `J` a jump; `T` the tape after a jump (step, leftmost cell,
  head cell, state, near-miss count, cells); `N` a round that found no jump; `HALT at`.
- `START`: a file whose last `T` line is the configuration to continue from.
- `tapeat.c`: plain simulation of any machine, printing the tape at given steps in the `T` format.

**Check.** On 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- the first 15 jumps reproduce, cell for cell, the tapes of
the original version (whose jumps were checked against plain C simulation to 2.9·10^11 steps), up to 6.65·10^11 steps;
the tapes at 1,069,418 and 106,434,757,175 steps were compared again with `tapeat.c`.

`machines_open.txt`: the 495 holdouts open on 6 December 2026 (status.json not decided, plus the six with their own
top-level folders). `SWEEP.md`: what the accelerator does on each of them.
