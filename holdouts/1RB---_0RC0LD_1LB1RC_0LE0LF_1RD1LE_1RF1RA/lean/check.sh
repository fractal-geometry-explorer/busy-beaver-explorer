#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean BPieces.lean Blocks.lean Series.lean CutRun.lean Invariant.lean Sweep.lean Cuts.lean Pair.lean
