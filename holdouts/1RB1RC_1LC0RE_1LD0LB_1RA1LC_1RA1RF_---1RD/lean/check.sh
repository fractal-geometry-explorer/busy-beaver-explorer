#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Frame.lean Pairs.lean Visit.lean EdgeCert.lean Edge.lean VisitSim.lean Bound.lean Answer.lean ChainCells.lean Chain.lean Epoch.lean
