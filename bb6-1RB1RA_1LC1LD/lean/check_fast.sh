#!/bin/bash
# The long run (FastRun.lean, native_decide with compiled code loaded); some minutes. Not part of check.sh.
set -e
cd "$(dirname "$0")"
../../tools/lean/check_native.sh . "Machine.lean Rules.lean Macro.lean Blocks.lean Recur.lean Count.lean Formula.lean Fast.lean" FastRun.lean
