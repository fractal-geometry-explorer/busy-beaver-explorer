#!/bin/bash
# Check this folder's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Core.lean Nine.lean Particle.lean Chain.lean NineChain.lean Made.lean Ground.lean Defects.lean Law.lean Touching.lean Local.lean Danger.lean Rhythms.lean Leaps.lean Edges.lean Tidy.lean TidyNine.lean Charge.lean Letters.lean FarEnd.lean Row.lean Play.lean WallNine.lean Detour.lean
