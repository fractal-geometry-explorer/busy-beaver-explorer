# Lead 24: 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE, rounds run (c/rounds.c)

Merged in busy-beaver-explorer PR 477 (run to 8e11 rules, 7.7e34 steps). Continued after the merge:
1.7e12 rules, machine step 743,014,260,877,902,563,955,948,922,307,203,344 (7.4e35), no halt, no new tape within 2
of the middle. The 16 even d with 0 < |d| <= 16 now have 53 hits (3.3 each), d = 0 none (about 3.6% for a random
orbit). log2.txt / log3.txt are the run logs; rounds.state resumes it:
  ./rounds 10000000000000 100000000000 rounds.state   (7.9 ns per rule; run from local disk, the mount is noexec)
