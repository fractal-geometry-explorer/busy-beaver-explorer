#!/bin/bash
# Checks parts of the run in Lean: parts.sh DIR K...  (called by run.sh).  Part K says that the run leads from the word
# S(K-1) to the word S(K); the last one, that it halts.  Waits for a word that states.sh has not written yet.
set -e
cd "$1"; shift; ulimit -s unlimited
e() { python3 -c "import math; print(round(${SC:-2320}*math.sqrt(4*$1)))"; }
word() {  # word K: S<K>.olean, the word as a Lean term
  [ -f S$1.olean ] && return 0
  while [ ! -f S$1.bin ]; do sleep 10; done
  printf 'import TM.ReturnParts\nnamespace TM.ReturnWalk\nstate S%s "S%s.bin"\nend TM.ReturnWalk\n' $1 $1 > S$1.lean
  lean -s 4000000 --load-dynlib="$RETURN_LIB" -o S$1.tmp$$ S$1.lean; mv S$1.tmp$$ S$1.olean
}
for k in "$@"; do
  [ -f P$k.olean ] && continue
  j=$((k-1)); if [ $k -gt 1 ]; then word $j; fi; if [ $k -lt 16 ]; then word $k; fi
  {
    if [ $k -gt 1 ]; then echo "import S$j"; fi; if [ $k -lt 16 ]; then echo "import S$k"; fi; echo "import TM.ReturnParts"
    echo "namespace TM.ReturnWalk"
    if [ $k = 1 ]; then echo "theorem p1 : part (10 ^ 15) (10 ^ $(e 1)) seedF S1 = true := by native_decide"
    elif [ $k = 16 ]; then echo "theorem p16 : check (10 ^ 15) ($(cat returns.txt) - 10 ^ $(e 15)) S15 = true := by native_decide"
    else echo "theorem p$k : part (10 ^ 15) (10 ^ $(e $k) - 10 ^ $(e $j)) S$j S$k = true := by native_decide"; fi
    echo "end TM.ReturnWalk"
  } > P$k.lean
  t0=$(date +%s)
  lean -s 4000000 --load-dynlib="$RETURN_LIB" -o P$k.tmp P$k.lean; mv P$k.tmp P$k.olean
  echo "part $k of 16 proved in $(($(date +%s)-t0)) s"
done
