#!/bin/bash
# No halt in 10^2500 steps for the four machines of FourRuns.lean, with compiled code loaded for native_decide.
# Give a name (LongTwin, LongSolid, LongSweep, LongDrain) to check one of them only.
set -e
cd "$(dirname "$0")"
F=(LongTwin.lean LongSolid.lean LongSweep.lean LongDrain.lean)
if [ -n "$1" ]; then F=("${1%.lean}.lean"); fi
../../../tools/lean/check_native.sh . "Machine.lean Macro.lean MacroRules.lean Rebuild.lean Trigger.lean FourRuns.lean Family.lean Jump.lean" "${F[@]}"
