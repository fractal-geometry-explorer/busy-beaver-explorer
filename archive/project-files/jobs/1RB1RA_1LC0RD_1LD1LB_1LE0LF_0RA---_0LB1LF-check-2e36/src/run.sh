#!/bin/sh
# Cross-check run for 0LB1LF: from the 1.17e31 checkpoint, with the main settings but fresh learned state and different chunk boundaries, to just past
# 2.0019e36. Logs visit states from the main job's earliest kept post-jump checkpoint on, for comparison.
M=1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF
LOGVIS=1e37 LOGVISFROM=2001812061501089481e18 LOGVISN=20000 LOGVISFILE="$LR_CKPT/vis.txt" LIN=1 COMPG=1 COMP=1 QMOD=0 GEN=1 PMAX=60 MEMGB=3 exec ./rsim_chain $M chain 2001812061501089483e18 600 2 > run.log 2>&1
