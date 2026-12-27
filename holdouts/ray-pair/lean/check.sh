#!/bin/bash
# Check this folder's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . M111043.lean M78071.lean Pair.lean
