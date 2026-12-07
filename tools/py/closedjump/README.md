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
- `cjk.py`, `verify_cjk.py`, `sweep_cjk.py`: the same certificates with **return context** (next section).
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

## Return context (cjk.py, 7 December 2026; leads-50-20261207 item 36)

`cj.py` assumes that a visit sent outwards in state q always comes back in the same state. `cjk.py` lets the answer
depend on the visit's **context**: the last k (sent, returned) pairs exchanged across the same boundary, for k = 0 to
K (default 4, the sweep used 6). Each level (and the hub, one k for both sides) carries a table
(context, q) -> return; the level outside checks every entry it is asked for, computing the context from its own
actual (entry, exit) pairs, which are the same pairs the inside saw as long as every earlier return was checked. A
level's joint state is (content, index in the periodic part of its input, inward context, outward context), so it is
still a finite system and its outward calls are still an eventually periodic word. Closure as before; a blank level
repeats an earlier one when the word, the inward k and the inward table on every key the earlier level looked up
agree.

Finding the tables: each level is run against a persistent copy of the real tape beyond it, so its calls are
answered by real excursions in chronological order. All k are tracked at once and a k is dropped as soon as one
context gets two different answers. When a k's joint state repeats, the table must stay consistent for a
confirmation stretch (3 times the inputs so far, at least 200) before it is accepted; without that stretch the hub
picks k = 0 after two calls and the first level outside rejects it (that was the commonest failure in the first
trial). `verify_cjk.py` is an independent checker; its docstring gives the induction argument.

Also fixed in `cj.py`: a block past the end of the written tape was padded to `start + w - ext` cells instead of `w`
whenever a tower went more than one level beyond the written cells, so such towers were computed on blocks of the
wrong width (the checker rejected the resulting certificates; nothing unsound was emitted).

Tests (`tools/tests/test_closedjump_ctx.py`): the counter 1RB1LA_0LA0RB with K = 0 and 6, every tampered entry
rejected; 1RB0RC_1LA1LB_---0LA and 1RB0RD_0LE---_1RD0LD_0RE1RD_1LE0LC, which `cj.py` cannot certify, are certified
with k >= 1 and verified; random and cut machines as for `cj.py`. On 6,000 random 3- to 5-state machines with one halt
(3,322 not halting within 10^5 steps; checkpoints 10^3 and 10^4, 20 s each) `cj.py` certifies 217 and `cjk.py` 235,
every certificate verified, including 6 that need k from 1 to 3.

### Result on the holdouts (7 December 2026)

No holdout is certified. All 608 machines of `BB6_holdouts_608.txt`, K = 6, the same checkpoints, hubs and widths as
`cj.py`, at most 90 s per machine (longrun jobs `closedjump-context-sweep-0..3`, about 7 core-hours; 231 machines used
the full 90 s): 0 certificates, 0 halts.

The failure has moved inwards. Counted over all attempts (hub choice × side × width): hub context conflict 40,914,
side context conflict 7,880, mismatch 3,326, excursion that does not come back 3,219, other 683. By each machine's
commonest failure: 468 machines fail mostly at the hub, 79 at a side level's own table, 34 on a mismatch, 21 on
excursions that do not return. A context conflict means that the real answers across one boundary, in the run
itself, are not a function of the last 6 (sent, returned) pairs. So the old "mismatch" was not a short-memory
effect: the answer of a side depends on information that arrives from far out at irregular times (a carry, a wall
that moved), which no bounded history of the boundary predicts. Return context helps small machines whose outer
blocks alternate a few answers (18 of 3,322 random machines gained), not the holdouts. Per-machine counts:
`/mnt/project-files/closedjump-context/sweep_608_K6.json`.

