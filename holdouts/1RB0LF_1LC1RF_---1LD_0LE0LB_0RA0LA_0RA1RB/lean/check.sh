#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Round.lean BounceRules.lean Bounce.lean Reset.lean Park.lean Steps.lean PP.lean Map.lean Orbit.lean Bound.lean Run.lean Hybrid.lean
