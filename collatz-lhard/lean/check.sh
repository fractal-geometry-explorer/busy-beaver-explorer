#!/bin/bash
# Check the Collatz L-hardness formalization with the shared build script (tools/lean). LEAN, LEANLIB as for
# tools/lean/check.sh.  Core Lean only, no Mathlib.
set -e
cd "$(dirname "$0")"
../../tools/lean/check.sh . Basic.lean Finite.lean Twelve.lean Ord.lean Axioms.lean
