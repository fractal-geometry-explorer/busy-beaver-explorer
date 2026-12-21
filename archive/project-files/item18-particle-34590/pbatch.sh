#!/bin/bash
# args: seed ntrials N
RANDOM=$1
for t in $(seq $2); do
  S0=$(( (RANDOM % 3 == 0) ? 1000000 : ((RANDOM%2)? 10000000 : 100000000) ))
  S0=$((S0 + RANDOM*37))
  J=$((1 + RANDOM % 40)); D=$(( (RANDOM%4) ));  D=$(( D<2 ? D-2 : D-1 ))
  ./pert $S0 $J $D $3
done
