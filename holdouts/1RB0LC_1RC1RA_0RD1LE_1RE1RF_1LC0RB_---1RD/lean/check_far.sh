#!/bin/bash
# The long run of FarRun.lean, with compiled code loaded: about 23 minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "FarBreaks.lean Machine.lean" FarRun.lean
