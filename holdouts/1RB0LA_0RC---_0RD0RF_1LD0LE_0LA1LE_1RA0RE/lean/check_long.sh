#!/bin/bash
# The long run (ListLong.lean, 10^25 steps, about eight minutes) with compiled code loaded (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean ListRules.lean ListMap.lean ListFast.lean" ListLong.lean
