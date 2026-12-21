# Helper threads for the late-cycler sweep

Owner thread: "Sweep holdouts for late-starting cyclers" (only it pushes to GitHub for this sweep).
Jobs: holdouts-late-cycler-sweep-t00 .. t15 (each ~26 machines, from 1e12 to 1e13 steps). Old jobs s0..s7 are STOPPED (re-sharded).

Assignment: owner t00-t03 + t05b + big (t05 was split: its huge machine 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC is job -big, the rest -t05b), helper A t04,t06,t07, helper B t08-t11, helper C t12-t15.

Each helper, until its four jobs are DONE:
1. python3 /mnt/project-files/tools/longrun/longrun.py run <its 4 job ids> --who "<helper thread title>"   (background, timeout 7200000)
2. send_later ~125 min: check `longrun.py status`, relaunch any of its 4 that are STALLED (if a container restart left a fresh lease, wait 5 min).
3. Each wake: run `sh /mnt/project-files/late-cycler-sweep/check.sh`. Any non-RUN line (TC, HALT, LOOP, RUNAWAY, OVERFLOW) for its jobs:
   verify a TC with tcverify.c in this folder (gcc -O2; ./tcverify MACHINE T1 T2 SIDE), then message the owner thread with the line and verifier output.
No GitHub pushes, PRs or comments. Don't edit the jobs' state. Results stay in the job folders under /mnt/project-files/jobs/.
