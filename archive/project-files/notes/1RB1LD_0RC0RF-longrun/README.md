# Long run of the event map of 1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF

Started 26 November 2026, 12:08 UTC. `pr2.c` is `c/passrun.c` of the machine's folder plus a `STATE [...]` line at
each doubling of the event count and a resume option.

    gcc -O3 -march=native -o pr2 pr2.c
    ./pr2 2e13 > run.log                       # from L [7, 2]
    ./pr2 2e13 EVENT l0 l1 ... >> run.log      # resume from a STATE line: EVENT is the number on the event line above it

About 5.7e7 events a second on one core (2^36 after 20 minutes, 5e12 a day). `run.log` in this folder is written
directly by the run; if the session that runs it ends, resume from the last STATE line.

If the map leaves its domain the program prints `LEFT DOMAIN` with the list. A "nested value 5" is a halt of the
machine, proved in Lean (`visitHalts_sound` in the machine's `lean/EventMap.lean`); values 2 and 3 are not decoded.

`resume.sh` restarts the run from the last STATE line of `run.log` if it is not running (the machine it runs on
restarts now and then). The first restart lost the log; it was restarted from the STATE at 2^35 events.

`bash resume.sh` restarts the run from the last STATE line of `run.log` if it is not running (the machine it runs
on restarts now and then). The first restart lost the log; it was restarted from the STATE at 2^35 events.
`CKPT event l0 l1 ...` lines are checkpoints every 2^33 events (about 2.5 minutes); a resume from one loses the
near-miss counts of the part of the doubling before it, so the counts on the next event line are then too low.
