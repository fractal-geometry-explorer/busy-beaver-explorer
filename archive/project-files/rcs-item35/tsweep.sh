#!/bin/bash
# usage: tsweep.sh MACHINE settings...
cd /home/user/bbe/tools/py/rcs
M=$1; shift
r=$(timeout 420 python3 rcs.py $M "$@" SEED=2e5 MAXPROC=1.5e5 2>&1 | grep -v "^proc" | grep -E "CLOSED|x |halts" | tr '\n' ' ' | cut -c1-220)
echo "$M $* :: ${r:-TIMEOUT}"
