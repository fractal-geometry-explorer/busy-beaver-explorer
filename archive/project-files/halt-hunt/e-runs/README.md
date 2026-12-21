# Section E follow-up runs (started 26 November 2026, 22:00 UTC)

Two single-orbit hunts, each ten times past the repository's run. State files are synced here every 10 minutes.

- crun/: 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD, `c/crun.c` of its folder, from 5.7e11 passes to 6e12.
  Resume: copy state.txt next to a build of crun.c, `./crun run 6000000000000 10000000000 state.txt >> run.log`.
- tent/: 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE, the new `tentfast.c` (src/, not yet in the repository), from
  5.07e12 rules to 5.07e13. Resume: `python3 gen_tab.py 12 40 tab12.bin; gcc -O3 -march=native -DNOSTEPS -o tenthunt
  tentfast.c -lm; ./tenthunt tab12.bin 50700000000000 100000000000 state.txt >> run.log`. A halt writes HALT.txt.
  src/README.md is the folder README with the new section drafted; the ranking note next to this file has one
  added caution. Neither is pushed yet: push together with the run results.
