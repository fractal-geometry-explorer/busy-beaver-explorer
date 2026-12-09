#!/bin/sh
# Check the Coq version of F11Shield.eqv against busycoq.
# usage: sh build.sh /path/to/busycoq      (a checkout of ccz181078/busycoq, branch BB6)
# Needs Coq 8.20 (tested with 8.20.1). Copies Eqv_F11Shield.v into verify/, builds the core it needs, and compiles it.
set -e
V=${1:?give the path of a busycoq checkout}/verify
HERE=$(cd "$(dirname "$0")" && pwd)
cp "$HERE/Eqv_F11Shield.v" "$V/"
cd "$V"
for f in LibTactics Helper Pigeonhole Eqb HashTable TM Compute Flip Permute Enumerate Individual BB62 Individual62 Eqv_F11Shield; do
  echo "coqc $f.v"; coqc -Q . BusyCoq -Q ./BigInt BigInt "$f.v"
done
