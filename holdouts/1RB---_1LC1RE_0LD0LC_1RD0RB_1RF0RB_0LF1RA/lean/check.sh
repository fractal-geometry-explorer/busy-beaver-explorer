#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Shapes.lean Count.lean Bits.lean Overflow.lean Phase.lean OrbitCheck.lean Steps.lean Queue.lean QueueRun.lean
