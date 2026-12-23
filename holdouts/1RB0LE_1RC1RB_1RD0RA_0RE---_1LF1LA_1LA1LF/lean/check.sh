#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Route.lean Pascal.lean Lucas.lean Absorb.lean Wall.lean Crossing.lean End.lean Race.lean Window.lean Start.lean HaltCert.lean
