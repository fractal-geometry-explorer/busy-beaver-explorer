#!/bin/bash
# 20,000 rounds, more than 10^11000 steps (Far.lean), with compiled code loaded for native_decide: about 4 minutes.
# The program is the twin's (its Program.lean), so its compiled code is made in the twin's folder.
set -e
cd "$(dirname "$0")"
./check.sh > /dev/null
S=../../1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/lean
../../../tools/lean/check_native.sh $S "Tokens.lean Total.lean Program.lean" > /dev/null
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
export LEAN_PATH="$LEANLIB:$(cd ../../../tools/lean && pwd)/out:$(pwd)/out"
echo "== Far.lean (compiled code loaded)"
$LEAN --load-dynlib="$(cd $S && pwd)/out/native/lib.so" Far.lean
echo "ALL CHECKED"
