#!/bin/bash
# One wall over any row of tokens 0, 1, 2 (WallStates.lean), in the kernel, about 3 minutes and 3 GB.  The modules before it are those of check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Macro.lean Cycle.lean Steady.lean Walls.lean Meetings.lean BadMeetings.lean Touching.lean RightEnd.lean Trip.lean Whole.lean Entry.lean Bulk.lean Family.lean QueueMap.lean Settled.lean Round.lean Groups.lean GroupMeetings.lean GroupGaps.lean Stretch.lean WallStates.lean
