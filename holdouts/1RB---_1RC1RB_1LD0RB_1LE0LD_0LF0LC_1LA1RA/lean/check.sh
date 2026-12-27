#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Sweeps.lean Collision.lean Particles.lean Seed.lean Retrace.lean Mirror.lean Cycle16.lean Return.lean Cycle16Glue.lean ReturnData.lean Forever.lean FromBlank.lean
