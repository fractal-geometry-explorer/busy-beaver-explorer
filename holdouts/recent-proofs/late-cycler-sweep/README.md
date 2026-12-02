# Late translated-cycler sweep of the open holdouts (1 December 2026)

Prompted by busycoq PR 125, where 1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA looked chaotic and turned out to be a
translated cycler that starts after about 1.565·10^12 steps (see `../upstream-prs-122-125-nov30.md`). Our earlier
translated-cycler rerun stopped at 2·10^9 steps.

## Result at 10^13 (2 December 2026)

**418 machines were run to at least 10^13 steps, and the 79 log-width counters in `lowtier.tsv` to 10^12. One
machine becomes a translated cycler: 1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA, at about 1.5655·10^12 steps, with
period 25,928 and shift 150 cells to the left.** That is the machine busycoq PR 125 proves nonhalting (it is still on
the 515 list because the PR is open). The sweep found it with no hint, so it is not a new result but confirms the
detector on a real holdout. The other 496 do not halt, become a translated cycler or loop inside a block in that
range. `results_1e13.tsv` has the final line for every machine.

The 10^13 tier ran as 17 longrun jobs over four threads (`holdouts-late-cycler-sweep-t00` … `t15`, `t05b`, `big`).
1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC had its own job: its tape grows by about 0.32 cells per step (3.18·10^9
cells and 2.5·10^8 runs at 10^13). From this run on, `sweep.cpp` stores states over 1 MB zlib-compressed and packs
a run into 8 bytes.

## Result at 10^12

**All 497 open machines of the 515 list that had no active long run were run to at least 10^12 steps. None
halts, none becomes a translated cycler, none loops inside a block, none runs away.** (The six skipped machines
are being run much further by their own jobs.) The run continues to 10^13 steps for every machine except the 79
counters in `lowtier.tsv`, whose tape grows a few cells per doubling of steps, so they can't become a translated
cycler at these scales. That run is the longrun jobs `holdouts-late-cycler-sweep-s0` … `s7`.

`results_1e12.tsv` has one line per machine at the time the last shard passed 10^12: block size K, steps reached,
macro steps, visited cells, number of runs on the tape, the step of the last record visit on each side, and the
skeleton-candidate count (below).

## Engine (`sweep.cpp`)

- The tape is a lattice of K-cell blocks, stored run-length encoded as two stacks. K (1 to 12) is chosen per machine
  as the fastest on a 3·10^7-step trial. A macro step runs the machine inside one block until it leaves the block.
  A chain step does a whole run of n equal blocks when the block transition comes back in the same state on the far
  side. Speed is about 10^9 steps/s per core on chaotic machines, and much faster on ones that compress.
- **Translated cycler test.** At each record visit (the head enters a block never visited before), the key (state,
  hash of the W blocks behind the head) is stored. For each side, the program tracks the farthest retreat from the
  record edge between consecutive record visits. Two record visits i < j with the same key, where no retreat between
  them went deeper than W, give a translated cycler. Then the segment the head reads during [t_i, t_j] is equal,
  shifted, at both times, and everything beyond the edge is blank. Two windows are used: 4096 cells at every record
  visit, and 131072 cells at every 16th record visit.
- **Checks.** `tcverify.c` re-checks a reported (t1, t2, side) by plain cell simulation with an exact tape
  comparison. On 4,500 random 4-state machines the detector reported 2,147 translated cyclers with t1 > 0, and all
  passed `tcverify`. The engine also finds the PR 125 machine on its own: TC on the left side at t2 = 1,565,544,715,741,
  period 25,928 steps, shift 15 blocks of 10 cells (150 cells), in 24 minutes on one core.
- Checkpoints follow the longrun contract (`$LR_CKPT/m<i>.bin`, varint-packed stacks). A resumed run gives the same
  step counts as an uninterrupted one.

## Skeleton recurrences (not proofs)

At record visits with at most 400 runs on the tape, the engine hashes the sequence of block values (counts dropped).
It flags a machine when the same skeleton recurs four times with the same count-difference vector each time. This
is the "defect list repeats while counts shift" pattern of PR 124. In this sweep it fires on 175 machines, mostly
bouncer- and counter-like tapes where the pattern is a regular sweep. It is a coarse filter, recorded per machine in
the `skel` column with the step and number of changing counts of the first hit. None of these is a proof. They need
a rule check (the closed-form step of a shifting configuration) before they mean anything.
