#!/bin/bash
# The long run (FarRun.lean, about 9 minutes), with compiled code loaded. The other files are checked by check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Map.lean Far.lean" FarRun.lean
