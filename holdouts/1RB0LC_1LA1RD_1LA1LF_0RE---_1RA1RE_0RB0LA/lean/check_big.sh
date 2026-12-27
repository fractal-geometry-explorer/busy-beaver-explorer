#!/bin/bash
# Two rounds of the family for every b >= 41 (RoundsBig.lean, about 1.6 * 10^9 moves of the checked simulator), with
# compiled code loaded for native_decide (tools/lean/check_native.sh).  The imported modules are checked by check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . \
  "Machine.lean Blank.lean Macro.lean Cycle.lean Steady.lean Entry.lean Bulk.lean Family.lean Sym.lean Rounds.lean" RoundsBig.lean
