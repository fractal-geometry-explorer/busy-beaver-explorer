#!/bin/bash
# Writes the words on the tape after 10^e(i) returns, e(i) = 2320*sqrt(i), i = 1..60, into DIR (states.sh DIR, called by
# run.sh); every fourth one stays, as S1.bin .. S15.bin.  Nothing here is trusted: the parts check the words.
# Start it again to go on after the last word it finished.  SC (2320) and LAST (16) in the environment: a shorter run.
set -e
cd "$1"; ulimit -s unlimited
e() { python3 -c "import math; print(round(${SC:-2320}*math.sqrt($1)))"; }
n=60; [ -n "$LAST" ] && [ $LAST -lt 16 ] && n=$((4*LAST)); last=0; for i in $(seq 1 $n); do [ -f w$i.bin ] && last=$i; done
for i in $(seq $((last+1)) $n); do
  in=start; [ $i -gt 1 ] && in=w$((i-1)).bin
  lean -s 4000000 --load-dynlib="$RETURN_LIB" --run ReturnGen.lean $in $(e $i) w$i.tmp
  [ $((i%4)) = 0 ] && { cp w$i.tmp S.tmp; mv S.tmp S$((i/4)).bin; }
  mv w$i.tmp w$i.bin; rm -f w$((i-1)).bin
done
