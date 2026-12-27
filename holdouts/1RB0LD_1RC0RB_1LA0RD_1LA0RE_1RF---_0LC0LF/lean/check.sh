#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Events.lean
# Tokens.lean, Total.lean (the words L, O, I and what "at most one defect" means) and Program.lean (blocks) live in another machine's folder.
S=../../1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/lean
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
export LEAN_PATH="$LEANLIB:$(cd ../../../tools/lean && pwd)/out:$(pwd)/out"
O="$(pwd)/out"
for f in Tokens Total Program; do echo "== $S/$f.lean"; (cd $S && $LEAN $f.lean -o "$O/$f.olean"); done
echo "== Defect.lean"; $LEAN Defect.lean -o out/Defect.olean
echo "== Lane.lean"; $LEAN Lane.lean -o out/Lane.olean
for f in Program17826 LaneRounds FarLink; do echo "== $f.lean"; $LEAN $f.lean -o out/$f.olean; done
echo "ALL CHECKED (the long run of Far.lean: check_big.sh)"
