#!/bin/bash
# The walk back from every threshold below 10^10, in four parts at once with compiled code (6 to 10 minutes on 4 cores).
# The results go to out/, where the `Long.lean` files of the three machines read them.
set -e
cd "$(dirname "$0")"
../check_native.sh . SieveLoad.lean
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
export LEAN_PATH="$LEANLIB:$PWD/../out:$PWD/out"
pids=()
for i in 1 2 3 4; do "$LEAN" --load-dynlib="$PWD/out/native/lib.so" -o "out/SievePart$i.olean" "SievePart$i.lean" & pids+=($!); done
for p in "${pids[@]}"; do wait "$p"; done
"$LEAN" -o out/SieveAll.olean SieveAll.lean
echo "ALL CHECKED"
