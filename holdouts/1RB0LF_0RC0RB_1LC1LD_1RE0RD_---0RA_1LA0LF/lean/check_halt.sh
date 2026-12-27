#!/bin/bash
# Check the halting proof with compiled code loaded (tools/lean/check_native.sh); about a minute.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Returns.lean" HaltLong.lean
