#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Pieces.lean Round.lean AnyModulus.lean NoModulus.lean Blocks.lean MillionRounds.lean LongKernel.lean Rare.lean
