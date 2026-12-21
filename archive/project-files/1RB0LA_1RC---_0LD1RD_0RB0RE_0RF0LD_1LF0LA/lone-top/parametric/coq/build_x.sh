#!/bin/sh
# Build the extended-digit files in busycoq's verify/ (Coq 8.18) after TCGenD.v and ExhaustD.v are built,
# plus TC_Borrow.v (from the borrow thread). Each file ends with Print Assumptions: expect "Closed under the global context".
set -e
for f in RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr OddX OddX2 Climb MarkX Bridge GapStep; do
  echo "== $f"; coqc -Q . BusyCoq -Q ./BigInt BigInt $f.v 2>&1 | grep -E "Closed|Axioms|Error" || true
done
# overflow (needs Middle, LeadDesc) and the tail step with cells
for f in Middle LeadDesc Overflow TailC; do
  echo "== $f"; coqc -Q . BusyCoq -Q ./BigInt BigInt $f.v 2>&1 | grep -E "Closed|Axioms|Error" || true
done
# the whole round: Run relation over the abstract state (ks, T, v, n), run_sound, round (needs RoundEnd.vo)
for f in RoundEnd Round; do
  echo "== $f"; coqc -Q . BusyCoq -Q ./BigInt BigInt $f.v 2>&1 | grep -E "Closed|Axioms|Error" || true
done
