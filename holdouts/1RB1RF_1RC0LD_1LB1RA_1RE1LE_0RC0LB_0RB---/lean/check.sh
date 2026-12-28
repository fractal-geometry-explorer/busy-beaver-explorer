#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Pass.lean VisitRules.lean Sweeps.lean StagePieces.lean Stage.lean Ladder.lean NestPieces.lean Nest.lean Rungs.lean NestFast.lean Walk.lean
