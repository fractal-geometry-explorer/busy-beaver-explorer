#!/bin/bash
# The long run of the fast simulator (FarRun.lean), with compiled code loaded for native_decide
# (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Seq.lean Sweeps.lean Invariant.lean Counter.lean Model.lean Halting.lean Changes.lean Cycle.lean Stall.lean Fast.lean" FarRun.lean
