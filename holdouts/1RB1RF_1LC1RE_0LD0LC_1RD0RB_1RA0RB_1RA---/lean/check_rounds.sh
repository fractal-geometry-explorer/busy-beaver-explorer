#!/bin/bash
# Check the long run on runs of digits (RoundsRun.lean) with compiled code loaded: about 2 minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RoundMap.lean Runs.lean Rounds.lean" RoundsRun.lean
