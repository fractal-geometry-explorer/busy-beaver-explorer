#!/bin/bash
# Rounds two to four of the family (RoundsFour.lean, about 6 * 10^9 moves of the checked simulator, on 4 cores 5 minutes), with
# compiled code loaded for native_decide (tools/lean/check_native.sh).  The imported modules are checked by check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . \
  "Machine.lean Blank.lean Macro.lean Cycle.lean Steady.lean Entry.lean Bulk.lean Family.lean Sym.lean Rounds.lean" RoundsFour.lean
