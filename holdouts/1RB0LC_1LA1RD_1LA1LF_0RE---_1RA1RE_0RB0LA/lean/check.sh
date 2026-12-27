#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Macro.lean Cycle.lean Steady.lean Walls.lean Meetings.lean BadMeetings.lean Touching.lean RightEnd.lean EndHalts.lean Trip.lean Whole.lean Entry.lean Bulk.lean Family.lean QueueMap.lean Settled.lean Round.lean Groups.lean GroupMeetings.lean GroupGaps.lean Stretch.lean StretchGone.lean OneWall.lean TwoWalls.lean OpenPlace.lean HaltingRow.lean LongToken.lean CleanEnd.lean TwoTogether.lean Merge.lean LongerGap.lean Sym.lean Rounds.lean WallWords.lean WallGroups.lean WallWalk.lean
