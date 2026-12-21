# Option 3 notes (thread "Refine the phase-orbit automatic analysis"), 9 Dec 2026

## Result: no local run exits except in state C, for every tail (checked by machine, not yet in Lean)

Code: `scratch/eng3/ctl/` (`pdsL.py`, `check.py`, `verify.py`).

Method: exact reachability of a pushdown system (post*, Schwoon's saturation algorithm).
- Configuration of the local run: `W u q> s v 0^inf`, W = everything left of the window (touch = exit).
- The tape **left of the head is kept exactly**, as a stack: head cell on top, then the cells toward the wall,
  bottom symbol W. Popping W = exit, recorded with its state.
- The tape **right of the head is cut to its nearest K cells** (state d = those K cells). Moving left pushes the
  written cell onto d (oldest falls off); moving right pops the nearest cell of d and the cell that comes into
  view at the far end is either 0 or 1 (both explored). Starts: d = nearest K cells of `1 encC(T)` for every T.
- Control states (d, q), 2^K * 6 of them; the stack language for each is computed exactly (regular).

`python3 pdsL.py K`:

| K | automaton transitions | exits |
|---|---|---|
| 4 | 572 | C, A |
| 6 | 1,818 | C, A |
| 7 | 3,426 | C, A |
| **8** | **6,557** | **C only** |
| 9..12 | 12,879 .. 101,208 | C only |

With K = 8 the automaton (2,644 states, 1,098 control states used, 6,557 transitions of which 1,672 are epsilon)
is closed: `check.py 8` re-checks, using only the final transition list, that every start is accepted, that every
transition of the machine maps accepted configurations to accepted ones (pop: target reachable by epsilon from the
new control; push: `a w` path to the same state), and that W is only read in state C. 3,805 checks, OK.
`verify.py 8` also confirms every configuration of 300 random concrete runs (10,177) is accepted.

So: **for every tail T, the local run from `(01)^4 B> 1 1 T` either halts, runs forever, or exits left in
state C.** (Halts are reachable in the abstraction, as they are concretely.) This is pure safety; it says
nothing about termination or about how far right the run reaches.

The mirror (right side exact, left side abstracted by a suffix DFA, `pds.py`) fails for every K: the left side
is what the machine wrote and loses everything once cut.

## What this does and does not give `halts_iff`

`fail` in `localEnd` has three causes: fuel runs out, the run leaves the window on the right, or it exits left in a
state other than C. The certificate removes the third, for every tail. The other two remain (termination with a
fuel growing with the tail, and the right reach bound; the model thread works on termination).

Note: a classical localEnd ("exit in C gives ps, Halts gives halt, otherwise loop") would remove hf trivially and
without any invariant, because the case split on Halts is itself the oracle; that makes `halts_iff` empty, so it
is not a route. phiG has to stay computable.

Plan: Lean lemma "lrun never returns exL in a state other than C" (certificate + closure check), then the reach
bound by the same pushdown method (it is also a safety property).

## Earlier attempt (for the record)

`ctlsat.py`: SAT search for one DFA over the whole configuration word closed under the machine: UNSAT at 4 states,
no answer at 6 states in 2 minutes. Abandoned for the pushdown method.

## Lean (9 Dec 2026, 06:40 UTC): done, but not queued

`scratch/eng3/ctl/lean/` (WallExit.lean, WallData.lean, WallCert.lean; generated data from `gencert.py` +
`genlean.py`). Against the pre-model MapG.lean (localEnd via `MR.lrun`), it proves:
- `lrun_exL_C`: for every tail and every fuel, the local run never returns `exL` in a state other than C;
- `localEnd_fail`: localEnd fails only for k < 3, fuel exhausted, or leaving the window on the right.
Kernel only (`decide +kernel`, standard axioms). The certificate is merged to 109 states / 405 edges / 1,098 control
triples, with the 8 right cells as an 8-bit number and the automaton as adjacency lists. One `decide +kernel` over
the whole check runs out of memory (> 14 GB); split into 22 chunks of 50 triples it passes in about 130 s at 3.3 GB
(the whole folder clean in 5 min). With `native_decide` it is a few seconds.

Not queued for the repo: the model thread's patch (`localrun-ends-unconditional`) replaces lrun in localEnd by the
block model and proves halts_iff without hf, so this is now only an independent cross-check of the exit state, and
it would add minutes to every Lean check. Re-target `lrun_exL_C` at a standalone statement if that is ever wanted.

## Right-reach bound (not finished, not needed any more)

`pdsM3.py` (left exact, right = 8 cells + a mode for the cells beyond: all blank / exactly j zeros then a marker M /
unknown then j zeros then M): 2 spurious violations for every marker distance (the head reaching M in A or B after a
long token sweep). The cause: the unknown region is refilled arbitrarily on every pass, so the content growth at the
end is not bounded. `pdsR.py` (right exact, left = suffix DFA) is worse. Concretely the head never goes more than 3
cells past the input (`over.py`, all tails of up to 8 blocks of 0..4).

## The method, for other machines

`pdsL.py` is generic apart from the start set: any "local run against a wall" question (which states can reach the
wall, can it halt) is decided exactly for the abstraction "left side exact, right side = nearest K cells". It runs in
seconds for K <= 10. Worth trying on other machines' local-run or wall-exit side conditions.
