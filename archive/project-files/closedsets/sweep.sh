#!/bin/bash
# sweep.sh MACHINE -> lines "MACHINE LEN T M KL KR result"
m=$1
for LEN in 1 2 3 4 5 6; do for MOD in 1 2 3 4 6 8 12; do for T in 2 3; do for K in "2 2" "3 3" "2 4" "4 2" "4 4"; do
  r=$(timeout 20 /tmp/rwlcps $m $LEN $T $MOD $K 300000 2>&1 | head -1)
  echo "$m $LEN $T $MOD $K ${r:-TIMEOUT}"
  case "$r" in NONHALT*) exit 0;; esac
done; done; done; done
