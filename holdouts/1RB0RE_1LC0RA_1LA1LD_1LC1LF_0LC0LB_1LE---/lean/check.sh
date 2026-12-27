#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean TailRules.lean Phase.lean TailPhase.lean Map.lean Twins.lean LocalRules.lean ModelRules.lean ModelRun.lean MapG.lean Adic.lean Leap.lean LongKernel.lean
