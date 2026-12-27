#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Pieces.lean Cases.lean Frames.lean Rules.lean Tokens.lean M158007.lean Link.lean Jump.lean Epoch.lean ResetRules.lean Reset.lean Epochs.lean Linked.lean Sim.lean Run.lean
