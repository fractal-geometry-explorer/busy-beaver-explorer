#!/bin/bash
# The halt of 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB, checked in Lean: run.sh DIR   (DIR: any folder with 3 GB free)
# Writes the words, checks the 16 parts (two at a time), and puts them together.  About 16 hours on 3 cores with 8 GB;
# start it again to go on after the last finished word and part.  LAST=3 SC=40 run.sh DIR tries the machinery in a minute.
set -e
H="$(cd "$(dirname "$0")" && pwd)"; mkdir -p "$1"; D="$(cd "$1" && pwd)"
LEANBIN="$(command -v lean)"; LEANLIB=${LEANLIB:-$(dirname "$LEANBIN")/../lib/lean}; export LEANLIB
"$H/../../../../tools/lean/check_native.sh" "$H/.." "Machine.lean Returns.lean"
export RETURN_LIB="$H/../out/native/lib.so" LEAN_PATH="$LEANLIB:$H/../../../../tools/lean/out:$H/../out:$D"
cp "$H/ReturnGen.lean" "$H/returns.txt" "$D"
export LEAN_NAT_MAX_SIZE=4294967296   # the later words are longer than the usual limit of 128 MB for a numeral
L=${LAST:-16}
"$H/states.sh" "$D" & s=$!
"$H/parts.sh" "$D" $(seq 1 2 $L) & a=$!
"$H/parts.sh" "$D" $(seq 2 2 $L) & b=$!
trap 'kill $s $a $b 2>/dev/null' EXIT
wait $s; wait $a; wait $b
python3 "$H/chain.py" $L ${SC:-2320} > "$D/Chain.lean"
cd "$D"; [ $L = 16 ] && echo '#print axioms H29825.halts' >> Chain.lean
lean -s 4000000 Chain.lean
echo "ALL CHECKED ($L parts)"
