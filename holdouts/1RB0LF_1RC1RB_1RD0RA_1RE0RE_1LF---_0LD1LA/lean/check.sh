#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Route.lean P121862/Machine.lean P121862/watch/Machine.lean P121862/watch/Pascal.lean P121862/Bounce.lean TwinBounce.lean TwinOdd.lean P58953/Machine.lean TwinE.lean JointE.lean AfterBreak.lean P58953/watch/Machine.lean P58953/watch/Pascal.lean P58953/watch/Absorb.lean P58953/watch/Wall.lean P58953/watch/Crossing.lean P58953/watch/End.lean P58953/watch/Race.lean P58953/watch/Start.lean NoBreakE.lean
