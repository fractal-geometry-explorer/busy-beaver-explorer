#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
# The long run (LongBound.lean, compiled code) is in check_long.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Route.lean Transducers.lean Rules.lean Lap.lean Regime.lean Mode.lean Regime2.lean SymRuns.lean WindowLaps.lean LongRun.lean Untouched.lean
