#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Leaves.lean Top.lean Ends.lean Reset.lean P10442/Machine.lean P10442/Rules.lean P10442/EPhase.lean P10442/Blocks.lean Mirror.lean
