#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Route.lean Xor.lean XorLucas.lean Danger.lean Hop.lean Gaps.lean Depth.lean Trip.lean Fast.lean Token.lean Cut.lean WholeTrip.lean FastTrips.lean
