#!/bin/bash
m=$1; out=$2
for OFF in 0 1; do for LEN in 1 2 3 6; do for MOD in 3 6 1; do for T in 2 3; do for K in "2 2" "3 3" "4 4" "6 6" "3 6" "6 3"; do
  r=$(OFF=$OFF timeout 20 ./rwlcps $m $LEN $T $MOD $K 300000 2>&1 | head -1)
  echo "$OFF $LEN $T $MOD $K ${r:-TIMEOUT}" >> $out
done; done; done; done; done
