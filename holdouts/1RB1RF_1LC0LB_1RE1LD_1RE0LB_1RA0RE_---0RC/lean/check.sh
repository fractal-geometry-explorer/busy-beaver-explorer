#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Counter.lean Visit.lean Overflow.lean Steps.lean Steady.lean Route.lean Dense.lean Block.lean Cleanup.lean Endc.lean Window.lean Lmode.lean Chain.lean BouncePart1.lean BouncePart2.lean Bounce.lean Epoch.lean Base.lean Sched.lean Endk.lean ArrivePart1.lean Arrive.lean EpochB.lean EpochG.lean Carry.lean Tail.lean TripE.lean Far.lean NormMap.lean NormLink.lean FarArr.lean FarGad.lean UpCounter.lean Gap.lean Filling.lean
