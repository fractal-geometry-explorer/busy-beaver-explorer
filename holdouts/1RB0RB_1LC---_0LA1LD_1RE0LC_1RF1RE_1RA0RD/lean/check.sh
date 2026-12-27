#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Route.lean P121862/Machine.lean P121862/watch/Machine.lean P121862/watch/Pascal.lean P121862/Bounce.lean TwinBounce.lean P121862/Twin.lean P121862/watch/Absorb.lean P121862/watch/Wall.lean P121862/watch/Crossing.lean P121862/watch/End.lean NoBreakB.lean
