#!/bin/bash
# Check this folder's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . M64715.lean M22247.lean Joint.lean Cert.lean Pair.lean
