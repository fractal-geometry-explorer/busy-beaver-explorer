#!/bin/bash
m=$1; out=""
for L in 1 2 3 4 5 6 7 8 9 10 11 12 14 16 20 24 28 32 40 48; do for T in 2 3 4; do
  r=$(bash -c "ulimit -v 2500000; timeout 20 ./repwl $m $L $T 300000 2000" 2>/dev/null || echo "TIMEOUT/OOM")
  out="$out $L,$T:${r%% *}"
  if [[ $r == NONHALT* ]]; then echo "$m DECIDED $L $T $r"; exit; fi
done; done
echo "$m none$out"
