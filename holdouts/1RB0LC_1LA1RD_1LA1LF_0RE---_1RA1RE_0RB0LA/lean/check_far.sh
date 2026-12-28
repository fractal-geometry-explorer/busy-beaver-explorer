#!/bin/bash
# Visits to the left end from blank tape: 2,500,000 for the first machine (FarA.lean, 6 minutes), 1,000,000 for the second one
# (FarB.lean, 1 minute), 1.4 GB, with compiled code loaded.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . \
  "Machine.lean Blank.lean Macro.lean Cycle.lean Steady.lean Walls.lean Meetings.lean BadMeetings.lean Touching.lean RightEnd.lean EndHalts.lean Trip.lean Whole.lean Entry.lean Bulk.lean Family.lean QueueMap.lean WallWords.lean WallGroups.lean WallWalk.lean" \
  FarA.lean FarB.lean
