#!/bin/bash
# Check the long run (Long.lean) with compiled code: about 6 minutes on four cores. LEAN, LEANLIB as for tools/lean/check.sh.
# The pieces Long1.lean to Long4.lean are checked at the same time, then Long.lean puts them together.
set -e
cd "$(dirname "$0")"
LIB=../../../tools/lean
"$LIB/check_native.sh" . "Machine.lean Rules.lean Deal.lean EventMap.lean Cost.lean" > /dev/null
LEAN=${LEAN:-lean}
[ -n "$LEANLIB" ] || LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"
export LEAN_PATH="$LEANLIB:$(cd "$LIB" && pwd)/out:$PWD/out"
jobs=()
for i in 1 2 3 4; do
  "$LEAN" --load-dynlib="$PWD/out/native/lib.so" "Long$i.lean" -o "out/Long$i.olean" & jobs+=($!)
done
for j in "${jobs[@]}"; do wait "$j"; done
"$LEAN" Long.lean
echo "ALL CHECKED"
