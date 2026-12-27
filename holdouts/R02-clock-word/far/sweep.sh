#!/bin/bash
# Finite-automata reduction from blank tape (farcheck with BLANK=1), for every machine in MACHINES and every DFA
# file given, on both sides (MIRROR=0: the DFA reads the left half; MIRROR=1: the right half).  One line per run.
# DFAs: dfa_window.py K M (last K cells, position mod M) and rundfa.py R C M (last R runs, lengths exact below C,
# then mod M); learned ones: ./learn MACHINE DFA STEPS MIRROR keeps only the transitions the real run uses.
# usage: sweep.sh MACHINESFILE DFA... > results.txt     (g++ -O2 -o farcheck farcheck.cpp first)
mf=$1; shift
for m in $(cat $mf); do for d in "$@"; do for mi in 0 1; do
  if [ $mi = 1 ]; then r=$(BLANK=1 MIRROR=1 timeout 60 ./farcheck $m A "" $d "" 2>&1 | tail -1)
  else r=$(BLANK=1 timeout 60 ./farcheck $m A "" $d 2>&1 | tail -1); fi
  echo "$m $(basename $d) $mi ${r:-TIMEOUT}"
done; done; done
