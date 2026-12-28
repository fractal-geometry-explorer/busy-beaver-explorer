#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Chain.lean ChainEnd.lean VisitRules.lean EndRules.lean Ends.lean UsedUp.lean RightUp.lean Carry.lean GoRules.lean GoRun.lean GoProof.lean
