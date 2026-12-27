#!/bin/bash
# The long runs on the list of counts (ListLong.lean, 10^21 steps for each of the three starts), with compiled code
# loaded for native_decide (tools/lean/check_native.sh).  About 4 minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean VisitRules.lean PassRules.lean TickRule.lean RoundRules.lean ListRun.lean ListBlank.lean" ListLong.lean
