#!/bin/bash
# Check the run over the levels (LevelRun.lean, Far/) with compiled code, four parts at a time. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
T="$(cd ../../../tools/lean && pwd)"
"$T/check_native.sh" . "Machine.lean Blank.lean DMRules.lean DMMap.lean Levels.lean LongRun.lean ShortDef.lean Short.lean"
export LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
export LEAN_PATH="$LEANLIB:$T/out:$PWD/out"
mkdir -p out/Far
rm -f out/Far/*.olean
seq 8 | xargs -P 4 -I{} sh -c '$LEAN --load-dynlib="$PWD/out/native/lib.so" -o out/Far/Part{}.olean Far/Part{}.lean && echo "part {} checked"'
"$LEAN" --load-dynlib="$PWD/out/native/lib.so" LevelRun.lean
echo "RUN CHECKED"
