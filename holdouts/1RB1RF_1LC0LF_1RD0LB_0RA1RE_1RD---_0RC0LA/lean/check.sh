#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Union.lean GroupsRaw.lean Groups.lean Pass.lean Front.lean Counter.lean Slot.lean NearEnd.lean FarEnd.lean ExcursionRaw.lean Excursion.lean ExcursionFam.lean XPass.lean Link.lean Start.lean Scan.lean Turns.lean Close.lean Clock.lean Value.lean GroupPot.lean ReadCert.lean Grow.lean Runs.lean Laws.lean Code.lean Lower.lean FarCert.lean FarEnd2.lean Window.lean Cost.lean Ends.lean Halting.lean Near.lean Jump.lean Long.lean FarTail.lean TailInv.lean OldTape.lean OldRead.lean
