#!/bin/bash
# The longest runs on the queue of blocks (QueueFarA.lean, QueueFarC.lean, QueueFarD.lean: 10^30 steps for each of the
# three starts), all three at the same time, with compiled code loaded. Needs three cores and about 10 GB of memory.
set -e
cd "$(dirname "$0")"
LIB=../../../tools/lean
"$LIB/check_native.sh" . "Machine.lean Blank.lean Rules.lean Refill.lean Conveyor.lean TripRules.lean Trip.lean Turns.lean TripRules2.lean Ext.lean End.lean Turn.lean TripRules3.lean Start.lean Round.lean RoundRun.lean CycleRules.lean Cycle.lean Queue.lean QueueRun.lean" > /dev/null
LEAN=${LEAN:-lean}
[ -n "$LEANLIB" ] || LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"
export LEAN_PATH="$LEANLIB:$(cd "$LIB" && pwd)/out:$PWD/out"
jobs=()
for s in A C D; do
  "$LEAN" --load-dynlib="$PWD/out/native/lib.so" "QueueFar$s.lean" & jobs+=($!)
done
for j in "${jobs[@]}"; do wait "$j"; done
echo "ALL CHECKED"
