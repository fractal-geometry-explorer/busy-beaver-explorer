#!/bin/sh
# usage: sh check_round.sh /path/to/busycoq   (ccz181078/busycoq, branch BB6; Coq 8.20.1)
# Builds in busycoq's verify folder: TCGenD.v (mkTCGenD.py of the relative 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA),
# ExhaustD.v (this machine's 18 tape rules), the relative's general files (busycoq/parametric; adapt() drops the rule
# arguments that Coq 8.20 no longer asks for and puts this machine's left end PB in place of blank tape), then
# TailH.v, ../../higher/round/NearEnd.v, Fill.v, Emerge.v, Clean.v and Grow.v, HoldRound.v, and the
# absorptions: Return.v, Count.v, Remains.v, Join.v, Marks.v, Open.v, Absorbed.v; the halting distance: Halt.v.  About 5 minutes, 80 s when TCGenD.vo is there.
# Expect only "Closed under the global context" lines after the headings.
V=${1:?give the path of a busycoq checkout}/verify
HERE=$(cd "$(dirname "$0")" && pwd)
REL=$HERE/../../../1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/busycoq
cd "$V" || exit 1
build(){ [ -f "$1.vo" ] && return 0
  for d in $(coqdep -Q . BusyCoq -Q ./BigInt BigInt "$1.v" 2>/dev/null | head -1 | sed 's/.*required_vo: [^ ]*\.v//'); do
    d=${d#./}; build "${d%.vo}"; done
  coqc -Q . BusyCoq -Q ./BigInt BigInt "$1.v"; }
adapt(){ sed -e 's/ top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0//' \
  -e "$( [ "$1" = Overflow ] || [ "$1" = OverSmall ] && echo 's/S2T ks 0inf/S2T ks PB/g; s/:: ks) 0inf/:: ks) PB/g')"; }
one(){ echo "== $1"; coqc -w none -Q . BusyCoq -Q ./BigInt BigInt "$1.v" 2>&1 | grep -E "Closed|Axioms|rror"; }
build ES_v3
python3 "$REL/mkTCGenD.py" PR_TranslatedCounter.v > TCGenD.new
cmp -s TCGenD.new TCGenD.v && [ -f TCGenD.vo ] && rm TCGenD.new || { mv TCGenD.new TCGenD.v; one TCGenD; }
cp "$HERE/ExhaustD.v" . && one ExhaustD
for f in RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr OddX OddX2 Climb MarkX Bridge GapStep Middle LeadDesc \
         Overflow OverSmall; do
  adapt $f < "$REL/parametric/$f.v" > "$f.v"; one $f
done
cp "$HERE/TailH.v" "$HERE/HoldRound.v" "$HERE/../../higher/round/NearEnd.v" "$HERE/../../higher/round/Fill.v" "$HERE/../../higher/round/Emerge.v" \
  "$HERE/../../higher/round/Clean.v" "$HERE/../../higher/round/Grow.v" .
cp "$HERE/Return.v" "$HERE/Count.v" "$HERE/Remains.v" "$HERE/Join.v" "$HERE/Marks.v" "$HERE/Open.v" "$HERE/Absorbed.v" "$HERE/Halt.v" .
for f in TailH NearEnd Fill Emerge Clean Grow HoldRound Return Count Remains Join Marks Open Absorbed Halt; do one $f; done
