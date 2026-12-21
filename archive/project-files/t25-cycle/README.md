# T25 cycle map work (thread "Close the cycle map for 1RB---_0RC0LF", 8 Dec 2026)

Machine 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC. Scratch tools, not in the repository.

- snap.c: `./snap t1 t2 ...` full tape at given steps (`step state pos L|R`). parse.py / numer.py: tokenise
  (a=001, b=0001 right; c=110, d=1110 left) and print entries as numbers.
- turns.c: `./turns FROM TO H` turning points of the head with hysteresis H (300 = round trips).
- cyc2.c (= tools/monolist/t25refills.c in the repo patch): refill starts and extensions.
- ex.py / ex2.py: symbolic exploration with bbtools.symtm (`python3 ex.py 'L ... D> ... R'`).
- closure/ (absrun.py, lookback.py, splitcross.py, start.py, t3.py, t5.py): prototype shape explorer. A list of
  entries is a Region token (template with variable k); crossing rules are discovered from one symbolic entry
  (plain carried context, lookback context = previous processed entry, k=0/k+1 splits). Reproduces the conveyor
  round trip from step 341,253 (A-phase zig-zag right, B-phase sweep left). Open problem: at the boundary turn the
  restored region is cut as the sweep left it ((010010)^k 0100100100) while the next zig-zag needs another cut;
  try_rotations() (A + Region(BA) + B) did not find it yet.

## 8 December 2026, later: rotations and the turn next to a 0-entry

- `lookback.py` now has `try_rotations2` (cuts a region at a different cell, e.g. the restored list left by the
  sweep `(010010)^k 0100100100` re-read as `(001001)^k 0010010001`, the `fE` form the zig-zag needs). `t6.py` is the
  driver with it: `python3 t6.py 341253 40` now crosses the boundary turn and runs round trip after round trip.
  What it still lacks: re-grouping the entries it pulls out of a region back into a region (`norm2.py` is a first,
  unfinished attempt: rotation-normalising cell strings breaks at instance boundaries), so the BFS does not close.
- Symbolic runs (`ex.py`, exact for all values) of the turn when the entry before the carried one is a 0-entry:
  `L 1110 1110 110 (110110)^x 1110 (110110)^y 1101 D> 11000100100 (100100)^q 1000100100 (100100)^r 101001 (001001)^n+1 001 0^inf`
  reaches `L 11 (110110)^x 11011011011011 01 (110110)^y 1101101101 (110110)^q 1101101101 (110110)^r 11011011 C> (001001)^n+1 001 0^inf`
  in 42q+42r+48x+48y+263 steps: the head does not return to the boundary but goes right complementing the whole
  restored list (C crosses an entry `hE` in 18q+24 steps with left context `110011`), then at the counter turns in B
  (`L 11011011 C> (001001)^n+1 001` -> `L B> 001001001 (010010)^n 010010010`, 8 steps) and sweeps left restoring
  everything, past the 0-entry, into the complemented list further left (F crosses `1110 (110110)^p` in 6p+4 steps).
  So this branch ends the conveyor pass early and restores the left list too; where it hands back is not mapped yet.
- `ztrace.py` style turning-point traces from artificial starts show further phases (repeated full-list
  complement passes, growth of `d^k` at the left end one per round trip); not all of them are reachable.

## 8 December 2026, evening: shapes are finite in practice; seeded check started

- `shapes.c` (`./shapes 1000000000 100`): every long head turn (span at least 1/6 of the tape) written at the
  level of entries, with exponents as parity classes. Right-side entries are always even (`b a^even`) or empty;
  left-side entries even except next to the head and a few frozen-boundary marks.
- `seeded/seeds.py`, `seeded/mkseeds.py`: the same turns abstracted into explorer configurations (lists of entries,
  0-entries included, as one region each: `[1110 (110110)^k]*` on the left, `[(001001)^k 0001]*` on the right;
  front, carried entry and counter as parity-keeping variables). All 18,526 long turns of the first 10^9 steps fall
  into 246 shapes (240 after normalising); the count reaches 245 at 5.7×10^8 steps and then stays put.
  `seeds.pkl` holds one configuration per shape.
- `seeded/seedcheck.py`: runs each shape symbolically (crossing rules found automatically, splits, rotations,
  regrouping with `regroup.py`) until it lands on a shape again. Not working yet: even the main conveyor shape does
  not land within the budget. Next: trace that shape step by step against `Trip.lean`'s `conveyor_step`.
- `ctl/`: a product closed-tape-language search (window of K cells × a DFA class of the rest), with DFAs learned
  from k-gram token languages. Spurious halts and millions of abstract states; set aside.
- Seeded check results (`seeded/res3_*.jsonl`, one line per shape: landing shapes with counts, unresolved branches):
  run with `python3 seedcheck.py A B BUDGET out.jsonl` over shape ids A..B (ids = rank by frequency in
  `seeds.pkl`; empirical transitions in `emp.pkl`). Landing is tested by sampling (instantiate the symbolic
  configuration with small values, abstract it like the seeds, look the shape up), so it is a map, not a proof.
  With lists of at least one entry: 223 of 240 shapes checked (the others hit the 30-minute limit), 157 land in every branch, none halts; the rest run out
  of budget (400 events), mostly the turn of the first kind (C at the end of the left list), whose "exactly one
  entry left" branches wander into tiny-list configurations that have no seed.
- Long run with budget 2000 (longrun jobs `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC-seedcheck-0..3`, stopped; partial
  results in `seeded/longrun_partial/`): the 7 shapes it finished still ran out of budget, with the branch count
  growing with the budget. The cause is the unfolding of lists: each time the head reaches into a list it splits into
  "this was the only entry" and "more entries follow", and these splits multiply over a round trip. More budget will
  not fix this. What would: let a list carry a lower bound on its length (taken from the seeds), so the
  "only entry" branch appears only where the real run can have a short list, or cross a list's last entry with a
  rule found like the crossing rules instead of by unfolding.
- Lower bounds on list lengths (`Region.lo`, taken as the minimum over all observations of each shape, `mkseeds2.py`
  -> `seeds2.pkl`; most lists have bounds of 6 to 29 entries): the "only entry" branches now appear only where the
  real run has short lists. The turn-of-the-first-kind shapes (ids 0, 2, 4, 6, 14, 31; `rt.jsonl`) still do not land
  within 400 events: they land on 2 to 8 shapes in some branches, and the rest keep splitting on parameter values
  (split counts of 100 to 160). Next idea: let a split on a variable that only feeds a list's length be absorbed
  (widen it back) instead of followed, and check landing at every event, not only at turns.
