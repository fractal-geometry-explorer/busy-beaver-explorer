# State-C start: the far end alone

Machine: DeepMind's table `1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RF---_0LD1RA` started in state C (Lean: halts iff the holdout
`1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` halts, `../lean/SyncDM.lean`). Orientation of `fe`: the head end (U, the
front block, the near digits) is on the left, the far digits and the tail on the right; checkpoints list the R stack
far end first.

- `clos.py`, `clos2.py`: the crossing lemma. For each word kind reachable from `W = 101111111` by full crossings and each
  state, a head entering a long uniform block at a word boundary either crosses it (translated cycle) or returns
  within 10 cells. At most one crossing state per side and kind.
- `fe.cpp`, `fe_main.cpp`: exact engine (raw steps, shift rules, DeepMind's side-call batch in closed form, item macro
  cache), with two hooks added here: `STOPATB=1` stops at the first batch point after the time limit, `SLOG`/`SLOGF`
  log far-end snapshots at batch points. `bash build.sh` builds it (needs libgmp-dev).
- `mksyn.py`: cut a real checkpoint at a far digit and put a fresh front `W^(10^K)` before it.
  `cmp.py`: compare far-end snapshot logs of a real and a synthetic run.
- `drive.py ck seg nseg log`: run `fe` in segments of `seg` seconds, re-cutting at each batch point at the first far
  digit with count >= 10^CUTEXP (default 15). `lr_far.py`: the same under `longrun`.
- `seed.ck`: synthetic start made from the true-orbit checkpoint of 14 December (`jobs/...-statec-fe-exact`, gen 9).
- `halt_pre.ck`: the last batch point before the halt (outermost far block 10,408). `halt_final.ck`: the halting
  configuration (state E reading 1, far end). `python3 drive.py halt_pre.ck 2 5 log` reproduces it in about 2 s.

Runs (21 Dec 2026): from `seed.ck`, far events when blocks of 4.6e5, 3.6e6 and 5.8e6 units run out, then the halt when
the 2.99e7 block runs out, about 3.6e7 far units in total (about 3 CPU hours). A second run cut at 10^20 halts in the same configuration: everything right of the 10^16 cut digit is identical (68 items), only that digit's own count differs (its near part was eroded differently).
The crossing rule is proved in Lean (`../lean/CrossX.lean`). Not proved: near-end liveness (the near end keeps crossing
the cut digit), and the induction from the crossing rule to 'the far end depends only on the number of crossings'.

Near end (23 Dec 2026): [`nearlive/`](nearlive/README.md) replays the whole tape with the near end simulated. It
reaches the same halt at failing call 117,256,850 from `seed.ck`'s orbit; computed with lower-bound digits and sampled
checks, not proved.
