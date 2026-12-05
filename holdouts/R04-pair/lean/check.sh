#!/bin/bash
# Check this folder's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . M83770.lean M175626.lean Joint.lean Cert.lean Pair.lean
