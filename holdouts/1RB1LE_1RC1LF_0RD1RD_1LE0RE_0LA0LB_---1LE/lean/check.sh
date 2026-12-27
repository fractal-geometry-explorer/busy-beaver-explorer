#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Chain.lean TimerMap.lean Bouncer.lean RoundLaw.lean OverflowLaw.lean SixLaw.lean EightLaw.lean Cycle.lean Counter.lean FastCycle.lean
