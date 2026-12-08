#!/bin/sh
# Check the Coq version of the three-machine result (CarryWave.eqv12, CarryWave.eqv13) against busycoq.
# usage: sh build.sh /path/to/busycoq      (a checkout of ccz181078/busycoq, branch BB6)
# Needs Coq 8.20 (tested with 8.20.1). Copies Eqv_CarryWave.v into verify/, builds the core it needs, and compiles it.
# Eqv_CarryWave.v takes about 9 minutes, almost all in the three cycle lemmas (t1_cycle, t2_cycle, t3_cycle).
set -e
V=${1:?give the path of a busycoq checkout}/verify
HERE=$(cd "$(dirname "$0")" && pwd)
cp "$HERE/Eqv_CarryWave.v" "$V/"
cd "$V"
for f in LibTactics Helper Pigeonhole Eqb HashTable TM Compute Flip Permute Enumerate Individual BB62 Individual62 Eqv_CarryWave; do
  echo "coqc $f.v"; coqc -Q . BusyCoq "$f.v"
done
