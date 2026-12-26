#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Route.lean Untouched.lean Wall.lean WallProof.lean RunLimit.lean RunLimitProof.lean TailRules.lean TailSearch.lean TailPass.lean TailSettle.lean TailClosed.lean TailStart.lean
