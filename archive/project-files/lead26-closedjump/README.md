# closedjump: nonhalting certificates in the blockjump shape

The block-cycle accelerator (`holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/py/blockjump`) cuts the tape into a
hub `W` and two sides of blocks, runs each block under the eventually periodic stream of visits it receives, and
checks every assumed return. A jump ends at a bound. This folder asks the question without the bound: if the hub's
configuration repeats, every block level is periodic with every return checked, and each side's tower of levels
closes, the jump never ends, so the machine never halts. That turns the accelerator into a decider for the simplest
counters (leads-50-20261206 item 26).

A side's tower closes in one of two ways:

- **finite**: some level makes no call outwards (the side is only ever visited to a bounded depth);
- **repeat**: over blank tape, the input of a level (its eventually periodic entry word in canonical form and the
  returns the level inside assumes for those states) equals the input of an earlier blank level `j`. Each level is a
  function of its input, its width and its cells, so the levels from there on repeat levels `j..` for ever (the
  widths repeat with the same period). A binary counter closes this way at the first blank level: one carry in,
  one carry out every 2^w inputs, and the same return.

## Files

- `cj.py`: the finder. `python3 cj.py MACHINE` runs from blank tape, and at 10^3, 10^4, 10^5, 10^6 and 4·10^6 steps
  tries hubs of 1 to 17 cells around the busiest cells and block widths 1 to 12 (uniform) or 1 to 16 (chosen per
  level); returns not yet known are learnt from a real excursion and then checked like the rest. Prints a JSON
  certificate, or `null`.
- `verify_cert.py`: an independent checker (imports nothing from here or from blockjump). It re-runs the start from
  blank tape (up to 10^7 steps), the hub, every level with the returns written in the certificate, and the closure.
  The docstring gives the argument that an accepted certificate proves nonhalting. `--from-config` skips the
  reachability check (the certificate then proves only that its configuration never halts).
- `jumpcert.py`: tries certificates at configurations blockjump reached (`T` lines of a run log, or the `results.json`
  of the generic sweep); those certificates carry `reach: blockjump`.
- `tools/tests/test_closedjump.py`: the counter 1RB1LA_0LA0RB is certified and verified; every tampered return is
  rejected; on 300 random 4-state machines and 300 cut holdouts (one transition replaced by a halt) all 16
  certificates found verify, and none of those machines halts within 2·10^6 steps.

## Result on the holdouts (6 December 2026)

No holdout is certified. All 608 machines of `BB6_holdouts_608.txt`, from blank tape at 10^3 to 4·10^6 steps, hubs of
1 to 17 cells, uniform and per-level widths: 0 certificates (about 20 minutes on 4 cores). At the end of blockjump's
run of 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- (3.02·10^119 steps) there is none either.

Where it fails, at 10^6 steps (hubs of 1, 3, 5, 7 cells around the two busiest cells, widths 1, 2, 3, 4, 6, 8, 12,
counted per hub and side): in 95 machines the hub itself never closes (an excursion does not come back within 10^5
steps, or the hub's own cells meet the halting transition under the learnt returns); in the other 513, a side tower
closes for some hub in 246 machines, but never both. The commonest failure (31,575 of 46,261 side attempts) is a
**mismatch**: a block leaves inwards in a state other than the one the level inside assumed, i.e. the return of a
visit depends on more than its entry state, so information flows back from far out. That is the expected boundary:
the holdouts are past bbchallenge's deciders, and a closed jump is a finite-state certificate of exactly the kind
those deciders already cover (a counter whose digits never talk back). At the jump ends of the generic blockjump sweep (`tools/py/blockjump`, all 469 open machines with recorded tapes,
`jumpcert.py` on every recorded tape line) there is none either.
