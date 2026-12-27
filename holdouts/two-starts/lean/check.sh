#!/bin/bash
# Check the four proofs with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Marker.lean Gas.lean WallsA.lean TieRun.lean WallsACore.lean WallsATwin.lean WallsB.lean
