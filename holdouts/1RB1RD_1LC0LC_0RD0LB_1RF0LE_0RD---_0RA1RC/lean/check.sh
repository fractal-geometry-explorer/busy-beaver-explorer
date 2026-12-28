#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. With an argument, such as `long`, also
# SeaRunLong.lean (10^18 steps, about 6 minutes).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Route.lean Bulk.lean Sea.lean SeaRun.lean Zones.lean ZoneRun.lean ${1:+SeaRunLong.lean}
