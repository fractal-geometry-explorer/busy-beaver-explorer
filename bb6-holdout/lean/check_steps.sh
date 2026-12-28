#!/bin/bash
# Check how long the three machines on this table run at least (thm/StartSteps.lean: 7*10^12 steps by the kernel, 10^29 with
# native_decide; about 5 minutes with check_starts.sh, which it runs first).  With --far also thm/StartStepsFar.lean: 5*10^36 steps,
# about half an hour more on four cores.
# usage: LEAN=/path/to/lean LEANLIB=/path/to/lib/lean ./check_steps.sh [--far]
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
LEANLIB=${LEANLIB:-$($LEAN --print-prefix)/lib/lean}
LEANC=${LEANC:-$($LEAN --print-prefix)/bin/leanc}
export LEANLIB
LEAN=$LEAN ./check_starts.sh
export LEAN_PATH="$LEANLIB:$PWD/out"
for f in HopSteps Sweep; do
  echo "== BB6/$f.lean"; $LEAN BB6/$f.lean -o out/BB6/$f.olean
done
# the modules the sweep runs through, as native code
mkdir -p cbuild/steps
OBJS=""
for f in Basic Cycles Rules Iter Rows Rows2 Marks Model Mid Pkt Pkt2 Gap2 Blk Contact Events PktRun Round SymForm SymRound SymSplit Meets RouteTree CleanTree RouteExplore HopSteps Sweep; do
  $LEAN BB6/$f.lean -c cbuild/steps/$f.c > /dev/null
  $LEANC -O2 -fPIC -DLEAN_EXPORTING -c cbuild/steps/$f.c -o cbuild/steps/$f.o
  OBJS="$OBJS cbuild/steps/$f.o"
done
$LEANC -shared -o cbuild/steps/libBB6steps.so $OBJS
for f in StartSteps $([ "$1" = --far ] && echo StartStepsFar); do
  echo "== thm/$f.lean"; $LEAN --load-dynlib=cbuild/steps/libBB6steps.so thm/$f.lean -o out/$f.olean
done
echo "STEPS CHECKED"
