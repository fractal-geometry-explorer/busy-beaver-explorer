#!/bin/sh
# usage: sh check_count.sh /path/to/busycoq   (ccz181078/busycoq, branch BB6, tested at 69c20cb, Coq 8.20.1)
# Builds TCD1.v (busycoq's translated-counter file up to count_maxQ, with D1 tops allowed; see mkTCD1.sh) and
# HoldCount.v. Expect "Closed under the global context" at the end. A few minutes, mostly ES_v3 and TCD1.
set -e
V=${1:?give the path of a busycoq checkout}/verify
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$V"
sh "$HERE/mkTCD1.sh"
build(){ [ -f "$1.vo" ] && return 0
  for d in $(coqdep -Q . BusyCoq -Q ./BigInt BigInt "$1.v" 2>/dev/null | head -1 | sed 's/.*required_vo: [^ ]*\.v//'); do
    d=${d#./}; build "${d%.vo}"; done
  coqc -Q . BusyCoq -Q ./BigInt BigInt "$1.v"; }
build ES_v3
coqc -Q . BusyCoq -Q ./BigInt BigInt TCD1.v
cp "$HERE/HoldCount.v" .
coqc -Q . BusyCoq -Q ./BigInt BigInt HoldCount.v | grep -v "Tactic call"
