#!/bin/bash
# The long compiled run (Long.lean, native_decide, about 7 minutes); not part of check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RoundRules.lean RoundsTM.lean Cost.lean" Long.lean
