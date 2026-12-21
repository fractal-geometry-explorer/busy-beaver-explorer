#!/bin/sh
# Rerun of 0LB1LF from 1.17e31 with the main settings, keeping every checkpoint, to find where two runs split after 2.4e32
# (one period-skipped to 2.0e36, the other jumped to 7.0e34 into a counter phase). Logs visit states from 2.3e32 on.
M=1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF
LOGVIS=1e33 LOGVISFROM=23e31 LOGVISN=50000 LOGVISFILE=/mnt/project-files/lead3-ef-siblings/0lb1lf-split-vis.txt LIN=1 COMPG=1 COMP=1 QMOD=0 GEN=1 PMAX=60 MEMGB=3 exec ./rsim_chain $M chain 1e33 600 2 > run.log 2>&1
