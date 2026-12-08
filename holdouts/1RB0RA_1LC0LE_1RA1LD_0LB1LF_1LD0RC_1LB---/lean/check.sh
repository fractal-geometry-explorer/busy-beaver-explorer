#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Macro.lean Reset.lean CarryRules.lean Carry.lean TailRules.lean TailRules2.lean TailEnd.lean Deep.lean Start.lean FrontRules.lean Front.lean OneRules1.lean OneRules2.lean OneRules3.lean OneRules4.lean OneRules5.lean OneRules6.lean OneRules7.lean OneRules8.lean OneRules9.lean OneRules.lean One.lean OneRun.lean Axioms.lean Sibling.lean
