#!/bin/sh
# usage: sh check_merge.sh /path/to/busycoq   (ccz181078/busycoq, branch BB6, tested at 69c20cb, Coq 8.18.0)
# Builds TCGenH.v (busycoq's translated-counter Section Gen for this holdout, see mkTCGenH.py), HoldRules.v (the
# section's local rules proved for this machine), HoldMerge.v to HoldMerge4.v (the merge). Each file ends with
# Print Assumptions lines; expect only "Closed under the global context". About 13 minutes, mostly TCGenH.
set -e
V=${1:?give the path of a busycoq checkout}/verify
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$V"
build(){ [ -f "$1.vo" ] && return 0
  for d in $(coqdep -Q . BusyCoq -Q ./BigInt BigInt "$1.v" 2>/dev/null | head -1 | sed 's/.*required_vo: [^ ]*\.v//'); do
    d=${d#./}; build "${d%.vo}"; done
  coqc -Q . BusyCoq -Q ./BigInt BigInt "$1.v"; }
build ES_v3
# Coq 8.20 has length_app etc.; older versions get them from the shim.
if coqc --version | grep -q "version 8\.\(1[0-9]\)\."; then cp "$HERE/Compat820.v" .; else echo > Compat820.v; fi
coqc -Q . BusyCoq -Q ./BigInt BigInt Compat820.v
python3 "$HERE/mkTCGenH.py"
coqc -Q . BusyCoq -Q ./BigInt BigInt TCGenH.v
for f in HoldRules HoldChain HoldMerge HoldMerge2 HoldMerge3 HoldMerge4; do cp "$HERE/$f.v" .; coqc -Q . BusyCoq -Q ./BigInt BigInt $f.v > $f.out; grep -v "Tactic call" $f.out || true; done
