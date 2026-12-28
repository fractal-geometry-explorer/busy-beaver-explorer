#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Events.lean Visit.lean Far.lean Word.lean WordRun.lean Deficit.lean B1Variants.lean JunkShapes.lean
