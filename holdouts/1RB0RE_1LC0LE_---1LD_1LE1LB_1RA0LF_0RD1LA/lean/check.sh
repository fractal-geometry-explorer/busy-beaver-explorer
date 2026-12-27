#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean EdgeCert.lean Edge.lean Macro.lean Chain.lean VisitRules.lean SymRun.lean Rebuild.lean Ends.lean Lists.lean Fast.lean FastRun.lean Phases.lean Endings.lean EndTable.lean Short.lean ShortTable.lean ShortEnd.lean JunkBase.lean Cases.lean CaseTable.lean
