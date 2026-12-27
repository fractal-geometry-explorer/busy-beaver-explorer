#!/bin/bash
# The long runs from defect to defect (Leapt1.lean to Leapt9.lean, 3 to 15 minutes each, four at a time), with compiled code loaded.
# The other files are checked by check.sh.
set -e
cd "$(dirname "$0")"
mkdir -p out
../../../tools/lean/check_native.sh . "Core.lean Nine.lean Particle.lean Chain.lean NineChain.lean Ground.lean Defects.lean Touching.lean Local.lean Leaps.lean Edges.lean" > out/native.log 2>&1
export LEAN=${LEAN:-lean}
export LEAN_PATH="${LEANLIB:-$(dirname "$(command -v "$LEAN")")/../lib/lean}:../../../tools/lean/out:out"
seq ${1:-1} ${2:-9} | xargs -P 4 -I {} "$LEAN" --load-dynlib=out/native/lib.so Leapt{}.lean
echo "ALL CHECKED"
