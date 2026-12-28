#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Chain.lean Cases.lean Map.lean Orbit.lean Rare.lean Walk.lean \
  ZRegion0.lean ZRegion1.lean ZRegion2.lean ZRegion3.lean ZRegion4.lean ZRegion5.lean ZMap.lean \
  Exits.lean ExitTab.lean ExitMap.lean Hybrid.lean
