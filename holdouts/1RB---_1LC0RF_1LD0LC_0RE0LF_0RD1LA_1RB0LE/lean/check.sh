#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean FarEnd.lean Lockstep.lean RightEnd.lean CarryData.lean Carry.lean Signals.lean SweepPieces.lean Sweep.lean Epochs.lean Present.lean Start.lean
