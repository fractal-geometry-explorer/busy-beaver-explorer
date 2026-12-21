#!/bin/bash
# grid.sh MACHINE -> prints first SAFE setting or NONE plus summary
m=$1; lim=${2:-400000}
for T in 1 2 3 4; do for K in 1 2 3 4 5 6; do for M in 1 2 3 4 6 8 12; do for W in 0 2 3 4 6 12; do
  if [ $W -ne 0 ] && [ $((M % W)) -ne 0 ]; then continue; fi
  if [ $W -gt $M ]; then continue; fi
  if [ $((2*(T-1+M))) -gt 64 ]; then continue; fi
  r=$(timeout 30 ./modrle2 $m $T $M $K $W $lim)
  case "$r" in SAFE*) echo "$m SAFE T=$T M=$M K=$K W=$W $r"; exit 0;; esac
  case "$r" in LIMIT*) echo "$m limit T=$T M=$M K=$K W=$W" >&2;; esac
done; done; done; done
echo "$m NONE"
