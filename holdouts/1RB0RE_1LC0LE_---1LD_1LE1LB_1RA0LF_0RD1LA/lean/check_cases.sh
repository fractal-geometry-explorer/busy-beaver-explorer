#!/bin/bash
# The kinds of junk with case splits (Cases.lean, CaseTable.lean, CaseRun.lean), with compiled code loaded for native_decide
# (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean SymRun.lean Rebuild.lean Lists.lean Fast.lean Phases.lean Endings.lean Cases.lean CaseTable.lean" CaseRun.lean
