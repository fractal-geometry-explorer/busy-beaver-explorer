#!/bin/bash
# The long run (FastLong.lean, 10^100000 steps), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean SymRun.lean Rebuild.lean Lists.lean Fast.lean" FastLong.lean
