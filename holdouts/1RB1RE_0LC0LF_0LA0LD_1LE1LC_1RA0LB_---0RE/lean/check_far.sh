#!/bin/bash
# The long runs (Far.lean, about 4 minutes), with compiled code loaded. The other files are checked by check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Lists.lean Leap.lean Contact.lean" Far.lean
