# Screen: can the LA2x5Halts.v "longitudinal" method apply to the BB6 holdouts?

Method in LA2x5Halts.v (ccz181078/busycoq @33209bc): one tape end is a periodic emitter;
every other cell is a one-way transducer (signals go out, the head always comes back in one
fixed state), so the signal stream can be pushed cell by cell until it hits the halt transition.

## 1. Syntactic check (exact)
The file's code needs every left move (or every right move) to go to the same state.
Across all 608 holdouts the minimum number of distinct target states is 2
(39 machines for L moves, 20 for R moves). No holdout qualifies as written.

## 2. Dynamic check (10^7 steps, ow.c / emit.c)
- For each machine and each orientation, find the split point beyond which every boundary is only
  ever crossed back in a single state (one-way flow), then test whether the stream entering that
  region is eventually periodic.
- 98 machines have such a region with a periodic input stream. In all of them the one-way region is
  the *simple* part: the stream is mostly constant (period 1), so the region is a plain sweep or a
  binary counter (e.g. the 1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_... family). The complicated behaviour is on the
  emitter side, which is not a periodic emitter (it is itself a growing counter or irregular).
- Only 9 have a non-constant periodic stream (period 2 or 4); all look like bouncer-style sweeps.
- So the method could certify the easy half of some machines, but whether they halt depends on the
  other half, which this method doesn't handle.

Outputs: ow1e7.txt (fraction of one-way boundaries), emit1e7.txt (split point, stream period).
Heuristic screen only, nothing proven.
