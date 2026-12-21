# 1-hour regaccel runs of the 88 machines in ../better.txt (2026-11-20/21)

- run1.py: one machine, best K/orientation from the screen, 3600 s, appends to long2.jsonl. go.sh: 4 at a time, 3.5 GB cap.
- go2.sh / redo.txt / long3.jsonl: reruns of the memory-capped and crashed ones, 2 at a time, 9 GB cap, 2 GB stack.
- No halts. 82 records beat holdouts/regaccel.json; 81 ledgers improved (PR from branch claude/project-thread-u4k7wa).
- Typical gain: about 2x the digits of the 600 s runs (e.g. 10^149124 -> 10^324388).
- Machines stuck: 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD (704 digits, no growth), and the dozen at 10^12..10^22.
- Crash every time (SystemError/RecursionError in E recursion, Python 3.13): 1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---,
  1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---, 1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA. Old bounds kept.
- Still memory bound at 9 GB: 1RB1LB_1LC1LA..., 1RB0RE_1RC0RF..., 1RB1RF_1LC1RD..., 1RB0LD_1RC---..., 1RB0RE_1LC0RA_0LD0LB...
- K=8 on 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA: 10^16 in 1868 s (worse than K=6: 10^35). k8.jsonl.
- Bug fixed: ndigits() overestimates by one for huge n; records with a 5-digit lead had digits-1 applied before writing.
- Tape periods of the 12 slowest: screen K already matched the period for all but two (see thread).
