#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Phase.lean Junction.lean JunctionPhase.lean Cross1.lean Cross2.lean Cross.lean CrossW.lean ReadWalk.lean RebuildComplete.lean Orbit.lean OrbitRun.lean Count.lean Far.lean
