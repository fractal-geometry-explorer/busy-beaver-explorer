#!/bin/bash
# segB.sh STATEFILE: 1e9 passes of the real orbit from a saved state (sample for the density at large |d|)
cd /mnt/project-files/1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD/calib
P=$(cut -d' ' -f5 "$1"); [ -s segB/$P.txt ] && exit 0
/tmp/claude-0/ncal "$1" 1000000000 segB/$P.tmp && mv segB/$P.tmp segB/$P.txt
