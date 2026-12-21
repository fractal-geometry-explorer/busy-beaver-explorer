#!/bin/sh
# Replay of 0LB1LF from 1.17e31 to 1e33 with the main settings, logging every rope-simulator jump and saving the states before and
# after each jump of 1e9 or more repeats, so that each one can be tested against direct simulation and the period skip.
M=1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF
C=$(date -u +%Y%m%dT%H%M%S)
mkdir -p /mnt/project-files/lead3-ef-siblings/0lb1lf-jumps/$C
exec env JLOG=1 JDUMP=/mnt/project-files/lead3-ef-siblings/0lb1lf-jumps/$C LIN=1 COMPG=1 COMP=1 QMOD=0 GEN=1 PMAX=60 MEMGB=3 ./rsim_chain $M chain 1e33 600 2 > /mnt/project-files/lead3-ef-siblings/0lb1lf-jumps/$C.log 2>&1
