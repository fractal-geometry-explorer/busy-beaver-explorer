#!/bin/bash
# The long run (FarRun.lean, native_decide with compiled code loaded); about 4 minutes. Not part of check.sh.
set -e
cd "$(dirname "$0")"
ulimit -s unlimited || true
../../../tools/lean/check_native.sh . "Machine.lean Far.lean" FarRun.lean
