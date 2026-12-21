#!/bin/bash
# longrun entry: the closed pass map of 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD to 6e12 passes; state and log in $LR_CKPT
exec ./crun run 6000000000000 10000000000 "$LR_CKPT/state.txt" >> "$LR_CKPT/run.log" 2>&1
