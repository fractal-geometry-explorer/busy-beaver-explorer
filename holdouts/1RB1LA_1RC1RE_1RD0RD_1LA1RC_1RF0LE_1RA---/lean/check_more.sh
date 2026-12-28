#!/bin/bash
# Check GrownMoreRuns.lean (more strings of the old row whose erased run becomes a stock, 70 certificates). The parts GrownMore1.lean ... GrownMore14.lean
# do not depend on each other; JOBS of them (default 3, up to 4 GB each) run at the same time. About 8 minutes. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
./check.sh
export LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
export LEAN_PATH="$LEANLIB:../../../tools/lean/out:out"
$LEAN GrownMoreDefs.lean -o out/GrownMoreDefs.olean
seq 14 | xargs -P "${JOBS:-3}" -I{} sh -c 'echo "== GrownMore{}.lean"; $LEAN GrownMore{}.lean -o out/GrownMore{}.olean || exit 255'
echo "== GrownMoreRuns.lean"
$LEAN GrownMoreRuns.lean -o out/GrownMoreRuns.olean
echo "ALL CHECKED"
