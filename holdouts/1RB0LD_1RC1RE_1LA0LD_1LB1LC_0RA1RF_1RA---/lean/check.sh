#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Halt.lean Insert_1RB0RE1LC0RE1.lean TwinMachine.lean TwinMacroRules.lean TwinMacro.lean Counter.lean VisitRules.lean
