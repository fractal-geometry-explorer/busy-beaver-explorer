#!/bin/bash
# 121 rounds of the run (HalvesFar.lean), with compiled code loaded for native_decide (tools/lean/check_native.sh).
# About 10 minutes.
set -e
cd "$(dirname "$0")"
ulimit -s unlimited || true
../../../tools/lean/check_native.sh . "Machine.lean Dialogue.lean DialogueFind.lean Halves.lean" HalvesFar.lean
