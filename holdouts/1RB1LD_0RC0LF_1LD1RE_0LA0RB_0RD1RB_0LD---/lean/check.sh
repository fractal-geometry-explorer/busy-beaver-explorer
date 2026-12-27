#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Carry.lean Visit.lean Far.lean VisitPow.lean Cascade.lean Shift.lean JunkShapes.lean Word.lean Deficit.lean WordRun.lean
