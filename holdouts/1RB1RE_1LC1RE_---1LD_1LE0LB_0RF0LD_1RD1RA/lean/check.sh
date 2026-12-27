#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Seq.lean Rules.lean MapDefs.lean MapRules.lean MapTrip.lean Map.lean Width.lean Walk.lean Few.lean
