#!/bin/bash
# Check the blank-side certificates with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../lean/check.sh . BlankSide.lean BlankSideCerts.lean BlankSideProof.lean
