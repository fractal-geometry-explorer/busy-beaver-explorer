#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean EPhase.lean Pieces.lean Norm.lean Phases.lean Few.lean Fatal.lean Ones.lean Doubling.lean Cost.lean
