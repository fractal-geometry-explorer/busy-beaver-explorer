#!/bin/bash
# The long run (LongBound.lean, native_decide) with compiled code loaded: no halt in the first 10^15 steps.  About 16 minutes, 0.7 GB.
# Needs leanc beside lean, e.g. LEAN=/opt/lean-4.34.0/bin/lean.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Crossings.lean Middle.lean QueueRun.lean QueueProof.lean" LongBound.lean
