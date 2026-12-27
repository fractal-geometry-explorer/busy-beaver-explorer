#!/bin/bash
# Check the long run (MapLong.lean): the pieces MapPiece*.lean are checked at the same time, with compiled code loaded.
# About 16 minutes on 4 cores. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
T="$(cd ../../../tools/lean && pwd)"
# compiles the modules to out/native/lib.so
"$T/check_native.sh" . "M25221.lean M78424.lean RulesX.lean RulesY.lean Doubling.lean MapRun.lean MapStates.lean" > /dev/null
export LEAN_PATH="$LEANLIB:$T/out:$PWD/out"
pids=()
for f in MapPiece*.lean; do
  $LEAN --load-dynlib="$PWD/out/native/lib.so" "$f" -o "out/${f%.lean}.olean" & pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done
$LEAN MapLong.lean
echo "ALL CHECKED"
