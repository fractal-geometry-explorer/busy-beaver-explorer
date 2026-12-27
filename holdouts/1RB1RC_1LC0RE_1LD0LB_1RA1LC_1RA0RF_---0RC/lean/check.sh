#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Frame.lean Pairs.lean Visit.lean VisitSim.lean Bound.lean Auto.lean Table.lean Fast.lean Period.lean
