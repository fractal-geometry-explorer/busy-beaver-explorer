#!/bin/bash
# Check GrownMoreRuns.lean (more strings of the old row whose erased run becomes a stock, 70 certificates), GrownTwiceRuns.lean (the last strings, 24 certificates)
# and GrownBetweenRuns.lean (a string between two erased runs, 12 certificates).  Then GrownNodes.lean (131 kinds of levels further back) and GrownAnswers.lean (the row further back answers, 52 cases), GrownRowCells.lean and GrownCounter.lean (the first digits of the new counter), GrownErasedCells.lean and GrownErased.lean (a real gap where a packet erases a run, 7 minutes), GrownUsedCells.lean and GrownUsed.lean (a real gap where the packets use up a run, 35 seconds); 10 of its certificates are in GrownFirstRuns.lean.
# The parts GrownMore1.lean ... GrownMore14.lean, GrownTwice1.lean ... GrownTwice4.lean, GrownBetween1.lean, GrownFirst1.lean and GrownNodes1.lean ... GrownNodes8.lean do not depend on each other; JOBS of them (default 3, up to 4 GB each) run at the same time.
# About 55 minutes. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
./check.sh
export LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
export LEAN_PATH="$LEANLIB:../../../tools/lean/out:out"
$LEAN GrownMoreDefs.lean -o out/GrownMoreDefs.olean
$LEAN GrownTwiceDefs.lean -o out/GrownTwiceDefs.olean
$LEAN GrownBetweenDefs.lean -o out/GrownBetweenDefs.olean
$LEAN GrownFirstDefs.lean -o out/GrownFirstDefs.olean
$LEAN GrownNodesDefs.lean -o out/GrownNodesDefs.olean
(printf 'GrownMore%s\n' $(seq 14); printf 'GrownTwice%s\n' 1 2 3 4; printf 'GrownNodes%s\n' $(seq 8); printf '%s\n' GrownBetween1 GrownFirst1) | xargs -P "${JOBS:-3}" -I{} sh -c 'echo "== {}.lean"; $LEAN {}.lean -o out/{}.olean || exit 255'
for f in GrownMoreRuns GrownTwiceRuns GrownBetweenRuns GrownFirstRuns GrownNodes GrownAnswers GrownRowCells GrownCounter GrownErasedCells GrownErased GrownUsedCells GrownUsed; do echo "== $f.lean"; $LEAN $f.lean -o out/$f.olean; done
echo "ALL CHECKED"
