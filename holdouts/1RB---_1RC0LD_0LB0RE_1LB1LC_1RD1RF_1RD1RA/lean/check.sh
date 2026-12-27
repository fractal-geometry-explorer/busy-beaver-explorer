#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean BPieces.lean Blocks.lean VisitRules.lean MainLoop.lean Pass.lean Rounds.lean PassForm.lean Merge.lean AddBlock.lean Long.lean RunLib.lean
