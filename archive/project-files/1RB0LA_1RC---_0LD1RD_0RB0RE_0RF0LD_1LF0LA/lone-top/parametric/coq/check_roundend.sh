#!/bin/sh
# usage: sh check_roundend.sh /path/to/busycoq   (ccz181078/busycoq, branch BB6, tested at 69c20cb; Coq 8.18.0 or 8.20.1)
# Builds TCGenD.v (mkTCGenD.py: busycoq's translated-counter theory without #428's own end-of-round hypotheses,
# about 40 s), ExhaustD.v (Exhaust.v on top of TCGenD) and RoundEnd.v (a few seconds).
# Expect "Closed under the global context" four times (exhaust_ours and the three theorems of RoundEnd.v).
V=${1:?give the path of a busycoq checkout}/verify
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$V"
build(){ [ -f "$1.vo" ] && return 0
  for d in $(coqdep -Q . BusyCoq -Q ./BigInt BigInt "$1.v" 2>/dev/null | head -1 | sed 's/.*required_vo: [^ ]*\.v//'); do
    d=${d#./}; build "${d%.vo}"; done
  coqc -Q . BusyCoq -Q ./BigInt BigInt "$1.v"; }
build ES_v3
python3 "$HERE/mkTCGenD.py" PR_TranslatedCounter.v > TCGenD.v
coqc -Q . BusyCoq -Q ./BigInt BigInt TCGenD.v 2>&1 | grep -i error
sed 's/Import Individual62 ES_v3 TCGen\./Import Individual62 ES_v3 TCGenD./' "$HERE/Exhaust.v" > ExhaustD.v
coqc -Q . BusyCoq -Q ./BigInt BigInt ExhaustD.v | grep -v "Tactic call"
cp "$HERE/RoundEnd.v" .
coqc -Q . BusyCoq -Q ./BigInt BigInt RoundEnd.v | grep -v "Tactic call"
