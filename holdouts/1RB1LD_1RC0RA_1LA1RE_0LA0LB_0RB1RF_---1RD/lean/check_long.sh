#!/bin/bash
# 2·10^8 steps of the counter map with step counts, with compiled code (Long.lean): no halt in the first 10^5900 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Model.lean Cost.lean" Long.lean
