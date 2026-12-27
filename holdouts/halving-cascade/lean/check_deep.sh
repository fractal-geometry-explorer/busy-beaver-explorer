#!/bin/bash
# The long runs (Deep.lean, about 4 minutes), with compiled code loaded. The other files are checked by check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Core.lean Nine.lean Ground.lean Rhythms.lean" Deep.lean
