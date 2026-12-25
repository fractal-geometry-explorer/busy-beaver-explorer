#!/bin/bash
# The halt from blank tape, in three parts:
#   1. the machine: rounds, fatal block, and the run to the first round start (../Reach.lean, compiled evaluation);
#   2. the arithmetic, with Mathlib (Arith/, lake build);
#   3. both together (halt/*.lean): the checked computation (native_decide) and the theorems `blank_halts0`, `blank_halts1`,
#      `blank_halts2`.  Halt2.lean computes with numbers of 408,503,000 bits: about 9 minutes on 4 cores, 10 GB.
# With file names as arguments (halt/Halt0.lean), only these are checked in part 3.
# Needs the toolchain in lean-toolchain and network access to cache.mathlib.org for the prebuilt Mathlib.
set -e
cd "$(dirname "$0")"
[ $# -gt 0 ] || set -- halt/*.lean
PREFIX="$(lake env lean --print-prefix)"
export LEAN="$PREFIX/bin/lean" LEANLIB="$PREFIX/lib/lean"
MACHINE="Machine.lean TripRules.lean RoundMap.lean Rounds.lean SameTable.lean HardRules.lean Hard.lean MergeRules.lean Merge.lean ExactRules.lean Exact.lean AllRounds.lean"
../../../../tools/lean/check_native.sh .. "$MACHINE"
(cd .. && LEAN_PATH="$LEANLIB:$PWD/../../../tools/lean/out:out" "$LEAN" --load-dynlib=out/native/lib.so -o out/Reach.olean Reach.lean)
[ -n "$NO_CACHE_GET" ] || lake exe cache get
lake build
P="$(lake env printenv LEAN_PATH)"
for f in "$@"; do
  out="$(LEAN_PATH="$P:$PWD/../out:$PWD/../../../../tools/lean/out" "$LEAN" "$f" 2>&1)" || { echo "$out"; exit 1; }
  echo "$out"
  if echo "$out" | grep -q "sorryAx\|error"; then echo "NOT CHECKED: $f"; exit 1; fi
done
echo "ALL CHECKED"
