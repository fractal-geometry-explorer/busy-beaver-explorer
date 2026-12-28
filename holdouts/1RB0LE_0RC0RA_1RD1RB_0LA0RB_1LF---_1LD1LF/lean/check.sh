#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Route.lean Transducers.lean SweepRule.lean Closed.lean SweepBound.lean Chain.lean Groups.lean GroupBound.lean Streams.lean
