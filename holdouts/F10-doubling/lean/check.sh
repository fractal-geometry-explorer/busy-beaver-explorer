#!/bin/bash
# Check this folder's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . M25221.lean M78424.lean RulesX.lean RulesY.lean Doubling.lean MapRun.lean Few.lean
