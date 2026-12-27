#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
# Rounds.lean needs its rounds compiled (check_native.sh). RoundsFar.lean takes four minutes: check_far.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean EdgeCert.lean Edge.lean Conveyor.lean LeftEnd.lean Blocks.lean
../../../tools/lean/check_native.sh . "Machine.lean LeftEnd.lean Blocks.lean" Rounds.lean
