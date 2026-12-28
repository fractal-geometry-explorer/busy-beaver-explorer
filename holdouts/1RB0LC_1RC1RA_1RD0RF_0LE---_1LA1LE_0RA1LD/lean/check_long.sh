#!/bin/bash
# The long runs with compiled code loaded: 10 to 50 minutes and up to 2 GB each, JOBS (default 2) at a time.
# The other files are checked by check.sh.   usage: check_long.sh [FILE...]   (default: BlocksLong StartBLong StartELong)
set -e
cd "$(dirname "$0")"
export LEAN="$(readlink -f "$(command -v "${LEAN:-lean}")")"
../../../tools/lean/check_native.sh . "Machine.lean Pulse.lean Blocks.lean Starts.lean" > /dev/null
export LEAN_PATH="${LEANLIB:-$(dirname "$LEAN")/../lib/lean}:../../../tools/lean/out:out"
[ $# = 0 ] && set -- BlocksLong StartBLong StartELong
printf '%s\n' "$@" | xargs -P "${JOBS:-2}" -I {} "$LEAN" --load-dynlib=out/native/lib.so {}.lean
echo "ALL CHECKED"
