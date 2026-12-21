#!/bin/bash
# usage: run4.sh MACHINE SIDE EV BUDGET TAG [extra env assignments...]
m=$1; side=$2; ev=$3; bud=$4; tag=$5; shift 5
evn=$(( $(printf '%d' "'$ev") - 65 ))
mir=0; [ "$side" = R ] && mir=1
mkdir -p /root/work/runs4
out=/root/work/runs4/${m}_${side}${ev}_$tag
env BBM=$m BBEV=$evn BBMIRROR=$mir BBNODE='.*' BBMOD=1 BBMOVES=150000 BBINNER=1 BBMAXPIECES=20000 "$@" timeout $((bud+120)) python3 /root/work/tool/pclosure_inner.py bfs $out.json 5 $bud > $out.log 2>&1
echo "$m $side$ev $tag: $(tail -2 $out.log | tr '\n' ' ' | cut -c1-300)"
