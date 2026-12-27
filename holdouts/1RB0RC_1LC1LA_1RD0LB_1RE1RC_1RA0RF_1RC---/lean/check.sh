#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Law.lean Reader.lean Trips.lean OneStop.lean Gate.lean Crossing.lean Growth.lean Count.lean
