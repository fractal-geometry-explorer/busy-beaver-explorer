#!/bin/bash
# No halt in the first 2^(10^10) steps (Long.lean).  The long part is shared by the three machines of this family and
# runs first if its result is not there yet (tools/lean/PowSieve/check_long.sh, 6 to 10 minutes on 4 cores).
set -e
cd "$(dirname "$0")"
./check.sh > /dev/null
L="$(cd ../../../tools/lean && pwd)"
[ -f "$L/PowSieve/out/SieveAll.olean" ] || "$L/PowSieve/check_long.sh"
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
LEAN_PATH="$LEANLIB:$L/out:$L/PowSieve/out:$PWD/out" "$LEAN" Long.lean
echo "ALL CHECKED"
