#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean EdgeCert.lean Edge.lean VisitRules.lean Visit.lean NoParityInvariant.lean Adic.lean Bottom.lean Epochs.lean Walk.lean
