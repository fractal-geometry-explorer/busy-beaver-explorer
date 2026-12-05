#!/bin/sh
# usage: sh check.sh /path/to/busycoq   (ccz181078/busycoq, branch BB6, tested at 69c20cb, Coq 8.20.1)
# Builds TCGen.v (PR_TranslatedCounter.v up to Module TM1) and TCNeighbour.v. Expect "2 goals" twice:
# for each machine only `exhaust` and the start-up run LevD remain. About 10 minutes, mostly TCGen.
V=${1:?give the path of a busycoq checkout}/verify
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$V"
L=$(grep -n "^Module TM1" PR_TranslatedCounter.v | cut -d: -f1)
head -n $((L-1)) PR_TranslatedCounter.v > TCGen.v
build(){ [ -f "$1.vo" ] && return 0
  for d in $(coqdep -Q . BusyCoq -Q ./BigInt BigInt "$1.v" 2>/dev/null | head -1 | sed 's/.*required_vo: [^ ]*\.v//'); do
    d=${d#./}; build "${d%.vo}"; done
  coqc -Q . BusyCoq -Q ./BigInt BigInt "$1.v"; }
build ES_v3
coqc -Q . BusyCoq -Q ./BigInt BigInt TCGen.v
cp "$HERE/TCNeighbour.v" .
coqc -Q . BusyCoq -Q ./BigInt BigInt TCNeighbour.v | grep -v "Tactic call"
