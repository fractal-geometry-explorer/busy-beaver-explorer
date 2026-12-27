#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean OddRuns.lean Rules.lean Counter.lean Count.lean LeftParts.lean LeftRules.lean Left.lean Frontier.lean Jump.lean JumpCheck.lean
