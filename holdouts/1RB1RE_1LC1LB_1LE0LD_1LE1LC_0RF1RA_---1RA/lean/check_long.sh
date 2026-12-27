#!/bin/bash
# The long run (EpochsLong.lean, 10^506,000 steps, about six minutes) with compiled code loaded (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean VisitRules.lean Visit.lean Epochs.lean" EpochsLong.lean
