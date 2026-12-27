#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Sweeps.lean Rules.lean Clock.lean HaltPred.lean Tokens.lean Counts.lean Round.lean RoundFast.lean PhaseMap.lean Starts.lean RoundStarts.lean
