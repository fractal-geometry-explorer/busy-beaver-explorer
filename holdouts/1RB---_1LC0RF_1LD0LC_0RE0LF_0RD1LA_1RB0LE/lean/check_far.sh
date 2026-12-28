#!/bin/bash
# The first twelve rounds of the countdown: no halt in 10^82 steps (Rounds1.lean to Rounds3.lean, Far.lean), with compiled code
# loaded for native_decide. About 12 minutes on three cores. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
ulimit -s unlimited 2>/dev/null || true
../../../tools/lean/check_native.sh . "Machine.lean Signals.lean SweepPieces.lean Sweep.lean Epochs.lean Present.lean Start.lean"
export LEAN_PATH="$LEANLIB:$(cd ../../../tools/lean && pwd)/out:$PWD/out"
pids=()
for f in Rounds1 Rounds2 Rounds3; do
  "$LEAN" --load-dynlib=out/native/lib.so -o out/$f.olean $f.lean & pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done
"$LEAN" -o out/Far.olean Far.lean
echo "ALL CHECKED"
