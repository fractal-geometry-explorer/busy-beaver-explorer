#!/bin/bash
# The long compiled run (Long.lean, native_decide, about 10 minutes); not part of check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean DMRules.lean DMMap.lean Cost.lean" Long.lean
