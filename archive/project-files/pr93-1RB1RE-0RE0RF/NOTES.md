# PR 93 engine run on 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF (thread "Run PR 93 engine on 1RB1RE triple")
Merged in PR #375. Engine sources: holdouts/<machine>/engine (build.sh). The run here is the watcher
(engine/watch.ml = zmon.ml) resumed from checkpoint zC.ck (OCaml Marshal of (state, fast step)).
Resume: ulimit -s unlimited; ./zmon3 C 1000000000000 zC.ck out.ck   (binary built on Ubuntu with OCaml 4.14)
A line "DANGER" in the log = possible halt (the next W steps reach D reading 0 next to a 1). None through 8.94M fast steps.
- 22 Nov 11:50 UTC: no DANGER through 20.5M fast steps; checkpoint zC.ck at fast 20,014,000, tape 2^4121 cells.
- 22 Nov 13:45 UTC: no DANGER through 30.4M fast steps; checkpoint zC.ck at fast 30,442,000, tape 2^4730 cells. Run stopped here (growth ~600 bits of tape per 10M fast steps).
- 22 Nov 21:55 UTC (thread "Classify rare raw steps"): engine/rawlog.ml logs every raw step. rawlog_0_30.4M.txt: 65 raw stretches of 9 shapes
  through fast 30,442,000; only S5 (the F1 event, 9x) has a leftward 0-read, always with 1110 beyond (one 0 short). rawlog_30.4M_on.txt:
  run from zC.ck (same shapes); its checkpoint is the scratch ckB.ck of that session (not saved unless noted below).
- Run from zC.ck stopped at the fast step above (see rawlog_30.4M_on.txt); its last checkpoint is zD.ck (Marshal of (state, fast step), resume with engine/out/rawlog C N zD.ck out.ck).
