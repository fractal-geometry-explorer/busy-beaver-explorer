#!/bin/bash
# usage: run1.sh MACHINE SIDE EV MOD BUDGET
m=$1; side=$2; ev=$3; mod=$4; bud=$5
evn=$(( $(printf '%d' "'$ev") - 65 ))
mir=0; [ "$side" = R ] && mir=1
out=/root/work/runs1/${m}_${side}${ev}_m${mod}
BBM=$m BBEV=$evn BBMIRROR=$mir BBNODE='.*' BBMOD=$mod BBMOVES=500000 timeout $((bud+120)) python3 /root/work/tool/pclosure.py bfs $out.json 5 $bud > $out.log 2>&1
echo "$m $side$ev m$mod: $(tail -1 $out.log)"
