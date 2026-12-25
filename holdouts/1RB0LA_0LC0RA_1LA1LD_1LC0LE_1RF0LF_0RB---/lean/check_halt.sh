#!/bin/bash
# Check the halt (Halts.lean): the 113 blocks of the cascade in blocks/B0..B7.lean, evaluated by native_decide with the
# compiled checker loaded (tools/lean/check_native.sh), JOBS files at a time (default 3, about 1.5 GB each).
set -e
cd "$(dirname "$0")"
LEAN=$(readlink -f "$(command -v "${LEAN:-lean}")"); export LEAN
export LEANLIB=${LEANLIB:-$(dirname "$LEAN")/../lib/lean}
TOOLS=$(cd ../../../tools/lean && pwd)
"$TOOLS/check_native.sh" . "Machine.lean Cascade.lean Fast.lean Source.lean Words.lean"
export LEAN_PATH="$LEANLIB:$TOOLS/out:$PWD/out"
mkdir -p out/blocks
check() { "$LEAN" --load-dynlib=out/native/lib.so -o "out/${1%.lean}.olean" "$1"; echo "ok: $1"; }
export -f check
printf '%s\n' blocks/B?.lean | xargs -P "${JOBS:-3}" -I{} bash -ec 'check {}'
check Halts.lean
