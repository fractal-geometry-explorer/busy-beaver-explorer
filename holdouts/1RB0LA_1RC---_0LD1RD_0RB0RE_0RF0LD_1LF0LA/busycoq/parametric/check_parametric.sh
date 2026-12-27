#!/bin/sh
# usage: sh check_parametric.sh /path/to/busycoq   (ccz181078/busycoq, branch BB6; Coq 8.18.0)
# Runs ../check_roundend.sh first if RoundEnd.vo is missing (TCGenD.v, ExhaustD.v, RoundEnd.v), then builds the
# middle of a round and the whole round (about 3 minutes). Every file ends with Print Assumptions:
# expect only "Closed under the global context" lines.
B=${1:?give the path of a busycoq checkout}
V=$B/verify
HERE=$(cd "$(dirname "$0")" && pwd)
[ -f "$V/RoundEnd.vo" ] || sh "$HERE/../check_roundend.sh" "$B"
cd "$V"
for f in RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr OddX OddX2 Climb MarkX Bridge GapStep Middle LeadDesc \
         Overflow OverSmall TailC Round LevelLaw Halt; do
  cp "$HERE/$f.v" .
  echo "== $f"
  coqc -Q . BusyCoq -Q ./BigInt BigInt "$f.v" 2>&1 | grep -E "Closed|Axioms|Error|rror:" || true
done
