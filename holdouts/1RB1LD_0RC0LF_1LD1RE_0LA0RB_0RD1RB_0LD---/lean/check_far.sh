#!/bin/bash
# The long run (FarRun.lean, native_decide with compiled code loaded); about 8 minutes. Not part of check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Visit.lean Far.lean" FarRun.lean
