#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Chain.lean Cases.lean Map.lean PairCount.lean Rare.lean Orbit.lean DeepMindMap.lean HaltCases.lean HaltIff.lean Coincidence.lean OddCases.lean MapOdd.lean Corner.lean MapAll.lean LongKernel.lean
