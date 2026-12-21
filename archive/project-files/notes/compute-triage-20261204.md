# Compute triage by halt odds, with a stop rule per long hunt (4 December 2026)

Work item 14 of next-30-20261204.md. Sources: `longrun.py status` at 09:30 UTC (18 jobs running, 6 queued),
halt-time-estimates-20261130.md, and each machine's README in busy-beaver-explorer/holdouts. Nothing was stopped by
this thread: each owner thread applies its own rule (`longrun.py stop <job> --why "compute triage 20261204: ..."`).

## The rule

Score each hunt by **lambda = expected halts per core-day at its current depth** (hazard per unit of progress times
progress per core-day). Progress per core-day usually falls as the run deepens, so lambda falls too.

- **Keep running** while lambda >= **0.005** (about one halt per 200 core-days; 4 cores for 50 days).
- **No halt model at all**: give it a fixed cap (at most about 2 core-days per further decade of steps or per stated
  milestone). At the cap, stop, and relaunch only once someone writes down a hazard estimate or a big speedup lands.
- **Halt possible only at known points** (collapses, run-outs, right-end events): run only up to the next forecast
  point when it is in reach, and probe the point ahead of time when a probe is cheaper than the run.
- **Bounded jobs** (fixed target, under ~2 days): let them finish; do not extend without a new reason.
- Every stop rule here is a default for the owner. An owner with a better estimate overrides it by writing the
  estimate next to the job (job title or the machine README).

## Running hunts

| Job (owner thread) | Cores | Where it is | Halt odds | lambda now | Stop rule |
|---|---|---|---|---|---|
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD-halt-hunt-3` (Find the halt of ...) | 1 | 3.36e13 passes, 3.4e11 passes/h | 0.24 expected hits per tenfold of passes (README, "Passes"). But about 3.4 hits were expected by now and none came (chance about 3%), so the model probably overstates the rate. | 0.025 on the model (0.0085 at 1e14, 0.00085 at 1e15); lower after the discount | **Run to 1e14 passes (about 195 h more, around 12 December), then stop.** Go on past 1e14 only if the near-miss calibration (zigzag starts near a halting row, 84 seen vs 97 expected at 1e11) is redone on the real orbit to date and still supports at least 0.2 per tenfold. Never 1e15 (about 120 days) without a new review. Still the best hunt on the board. |
| `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA----lean-run` (Simulate collapse pair halt points) | 1 | 2.6e261 steps, about 5 h per decade | Halts only at a collapse (cycle law). The next collapse is forecast near 10^1315 steps, about 220 days away. | about 0 | **Stop now.** Relaunch only if a forecast puts a collapse within about 20 decades. |
| `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC----lean-run3` (same) | 1 | 2.0e261 steps | Next collapse (the oldest digit runs out) forecast near 10^350, about 19 days of one core. Collapses of this kind were passed twice without a halt. | about 0 until 10^350 | **Stop now and probe the 10^350 collapse ahead of time** (today's tape with the oldest digit set to 0, as was done for 10^192 and 10^228). Relaunch the run to 10^350 only if the probe halts or is ambiguous. |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC-bacc` (Lead 16 0RE1LC run) | 1 | 7.23e13 steps, 2.6e11 steps/h, 166 h so far | No model: the irregular list is not decoded. One more decade (to 7e14) would cost about 100 core-days. | unknown, presumably tiny | **Cap at 1e14 steps** (about 107 h more), then stop until there is a halt model or a faster engine. |
| `...0RE1LC-plaincheck-0/1/2` (same) | 3 | plain re-runs of bacc segments, up to 7.22e13 | They raise trust in the no-halt bound; they cannot find a halt that bacc missed except by finding a bacc bug. | 0 (verification) | **Stop now** (frees 3 cores). bacc keeps a checkpoint every 2e11 steps, so if bacc ever reports a halt, re-run the plain check on that one segment. The page can keep claiming the plain bound reached so far. Their checkpoints are 35 to 236 minutes old, so a restart loses work anyway. |
| `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF-chain-engine3` (Extend the 0LB1LF no-halt bound) | 1 | 10^31.76 steps, about 30 h per decade | No model: the irregular part is not understood. | unknown | **Cap at 1e32 steps** (about 7 h more), then stop. Relaunch with a hazard estimate or a new speedup. |
| `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB----word-pass-g` (Decode carry junk) | 1 | round 12.34M of 15M, about 60k rounds/h (slows as the word grows) | A halt needs a dangerous junk event (a count 3 in the digit before the junk). About 100 junk events so far, all the same safe kind (level 2, deficit 3). Rule of three: under 3% per junk event, which only bounds lambda (below about 0.35); the true rate looks structurally 0. | unknown, bounded | **Finish to 15M (about 45 h), then stop** unless a junk event of a new kind appears (any other level or deficit, or a count 3 before the junk). Better use of the effort: prove or refute "a round never ends digit, digit (count 3), junk". |

Bounded jobs that should just finish: `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB-evmap-far` (90% of its log10 c target of 1e6),
the two `pascal-list-1e8` runs (about 20% done, about 6 h left), and the seven `chunkrun-1e13` jobs (about 1 h each).
Not hunts, so not scored here: `tokfar-deep-shard00..03` (4 cores) and `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD-octl10-e48`.

## Stopped or candidate hunts

| Hunt | Halt odds | lambda | Rule |
|---|---|---|---|
| Vampire orbits O1 `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE`, O3 `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---`, O4 `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` / `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` (`vstream.c`, as for O2) | An outside repository reports halts at Bells 7.47e11, 1.96e12, 1.94e12. O2's reported halt was reproduced here exactly. | about 0.06 (O1, about 16 core-days) and about 0.02 (O3, O4, about 40 to 48 core-days each), if the reports hold | **Best use of freed cores.** First check that busycoq BB6 or cryptids does not already contain these halts (the fork's default branch has no BB6 files, so this could not be checked here). Then run O1 first, then O4 (one run settles two holdouts), then O3, as longrun jobs with context counting so the Lean table can be completed. |
| `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` event map (`notes/1RB1LD_0RC0RF-longrun`, finished at 2^40 events, 5.4 h) | About 0.01 halting lists per doubling (power-law fit to near misses; README calls a halt more likely than not, around 2^70) | 0.044 for 2^40 to 2^41, 0.022, 0.011, 0.0056 for 2^43 to 2^44, then below threshold | **Relaunch as a longrun job to 2^44 events** (about 81 h of one core, about 0.04 expected halts), then stop. Caveat: leaving the domain with value 2 or 3 is not decoded; only value 5 is a proved halt. |
| `1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA-8th-right-end` | The 8th right-end event comes no earlier than wall visit 10^(8.73e146) | 0 | **Keep stopped.** |
| Item 13, `1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA` past phase 800 | Checked 4 Dec (`1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/invariant/NOTES.md`): the "no 1 mod 4 zero run" invariant is false (phase 376 has one, no halt follows) and is not the halting condition. The real separator is that every run of ones C erases has length 0 or 1 mod 4; that held on about 7e9 runs, and every halt from random starts breaks it. | about 0 | **Do not give it longrun time.** Running further only adds statistics; the next step is a proof of the C-run invariant at the turning point and the phase change. |
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD-halt-hunt-2` (stopped, replaced by -3) | | | Leave stopped; its generations can be cleaned up. |

## What this frees

Stopping now: the 3 plaincheck workers and both collapse-pair runs, so **5 cores at once**. Within about 2 days:
0LB1LF (1), the carry-junk pass (1) and Lead 16 bacc (1), **8 cores in all**. Suggested use, in order:
vampire O1, then the 1RB1LD_0RC0RF event map to 2^44 (small), then items 13 and 5 of next-30 as the coordinator asked,
then vampire O4 and O3.

## Re-check

Re-run this triage when any of these hunts reaches its cap, or once a week. Recompute lambda from the job's
current rate (`longrun.py show <job>`, progress over chunk times).
