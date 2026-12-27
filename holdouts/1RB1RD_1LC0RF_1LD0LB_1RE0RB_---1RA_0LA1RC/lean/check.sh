#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean EdgeCert.lean Edge.lean Rules.lean VisitRules.lean
# The rules on lists and the fast run, with this machine as the twin of 1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA (Twin.lean there).
../../../tools/lean/check.sh ../../1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/lean Machine.lean Blank.lean SymRun.lean Rebuild.lean Lists.lean Fast.lean Twin.lean
