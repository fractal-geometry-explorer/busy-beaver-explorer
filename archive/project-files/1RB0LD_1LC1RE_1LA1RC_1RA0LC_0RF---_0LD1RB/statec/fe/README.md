# fe: exact engine for the state-C true orbit (14 Dec 2026, brainstorm item 1)

Engine: fe.cpp + fe_main.cpp (C++/GMP). Two-stack run-length tape; raw steps, shift rule,
region macros, item-level macro cache, and DeepMind's `.b` side-call batch applied in one
closed-form step (first-failing call T*), with lazy digit parsing.

Checks done:
- rawcheck vs plain simulator: 3M steps on small.ck / small1.ck, identical (versions before
  item macros; use NOIMAC=1 for future rawchecks).
- CHECKBATCH: one-shot T* batch == greedy halving series on ~3,400 batches.
- cmp_dm.py: DeepMind engine's 40 post-batch configs all found, in order, among fe's 47
  batches from true.ck (true orbit, ~2.87M commands from blank).

Key finding: on the true orbit the near end is in a sustained growth phase. Within ~20k
far-end units the number of big runs went ~440 -> 1,383 and the largest count 1e262 -> 1e838
(about +20 runs and +10 decimal orders per ~650 units). Cost per unit grows linearly, so an
exact replay to the predicted far-end halt event (~4e7 units, v3 event 18) needs on the order
of 1e13 digit crossings: infeasible. The v4-pre18 "halt" started from a desynchronized state
and its near end was assumed to settle; on the true orbit it does not settle.

Far end: blocks follow the countdown law exactly (block k from the far end loses 4^(k-1) per
unit). Example: v3 event 4 predicts k3 = 10040129 at k2 = 124549; fe observed 10040123
(within period phase).

Longrun job 1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB-statec-fe-exact replays the true orbit
and logs far-end tails (log.json) to compare with v3 event times (e4 ~2.8k, e7 ~13.7k,
e9 ~136k, e11 ~156.5k, e13 ~204k units).

Longrun result (stopped 05:47Z, 14 Dec, generation 8): one exact far-end event observed. The nearest
block (2,348 at 05:33Z) ran out; the next block (9,551,325) took over at rate 4 per unit
(9,531,986 -> 9,523,496 over the next 240 s), consistent with the countdown law. The rate had fallen
to ~9 units/s; the next far event is ~2.4e6 units away, so the job was stopped. Resume with
`longrun.py retry` + `run` if wanted.
