#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean MirrorMachine.lean MirrorRules.lean MirrorClock.lean MirrorTick2.lean MirrorBridge.lean HaltPred.lean PhaseMap.lean Starts.lean Digits.lean Runs.lean
