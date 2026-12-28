#!/bin/bash
# Check GrownMoreRuns.lean (more strings of the old row whose erased run becomes a stock, 70 certificates), GrownTwiceRuns.lean (the last strings, 16 certificates)
# and GrownBetweenRuns.lean (a string between two erased runs, 20 certificates).
# The parts GrownMore1.lean ... GrownMore14.lean, GrownTwice1.lean ... GrownTwice4.lean and GrownBetween1.lean, GrownBetween2.lean do not depend on each other; JOBS of them (default 3, up to 4 GB each) run at the same time.
# About 15 minutes. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
./check.sh
export LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
export LEAN_PATH="$LEANLIB:../../../tools/lean/out:out"
$LEAN GrownMoreDefs.lean -o out/GrownMoreDefs.olean
$LEAN GrownTwiceDefs.lean -o out/GrownTwiceDefs.olean
$LEAN GrownBetweenDefs.lean -o out/GrownBetweenDefs.olean
(printf 'GrownMore%s\n' $(seq 14); printf 'GrownTwice%s\n' 1 2 3 4; printf 'GrownBetween%s\n' 1 2) | xargs -P "${JOBS:-3}" -I{} sh -c 'echo "== {}.lean"; $LEAN {}.lean -o out/{}.olean || exit 255'
for f in GrownMoreRuns GrownTwiceRuns GrownBetweenRuns; do echo "== $f.lean"; $LEAN $f.lean -o out/$f.olean; done
echo "ALL CHECKED"
