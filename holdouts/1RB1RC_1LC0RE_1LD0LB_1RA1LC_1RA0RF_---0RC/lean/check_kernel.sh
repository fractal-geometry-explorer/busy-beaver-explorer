#!/bin/bash
# The kernel-only bound (KBound.lean): no halt in the first 84,442,906,615 steps, in 336 runs of the visit
# simulator of at most 500 visits each, evaluated by the kernel (KB0-KB3, about 27 minutes and 3.4 GB each when
# built in parallel).  Not part of check.sh, so the weekly run stays short.  The states between the runs are
# printed by KDump.lean (compiled simulator, about a minute) and written into KData/KB*/KBound (not tracked) by
# ../py/gen_kbound.py.  LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
./check.sh
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
LEAN_PATH="$LEANLIB:$PWD/../../../tools/lean/out:$PWD/out" "$LEAN" KDump.lean > out/kdump.txt
python3 ../py/gen_kbound.py out/kdump.txt
../../../tools/lean/check.sh . Machine.lean Blank.lean Frame.lean Pairs.lean Visit.lean VisitSim.lean Bound.lean KData.lean \
  KB0.lean KB1.lean KB2.lean KB3.lean KBound.lean
