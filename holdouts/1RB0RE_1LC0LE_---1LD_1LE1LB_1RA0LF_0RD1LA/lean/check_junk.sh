#!/bin/bash
# The tables for the junk behind the ones (Junk1.lean to Junk4.lean, Junk.lean), after check.sh.  LEAN, LEANLIB as for tools/lean/check.sh.
# Two tables at a time: 5 minutes, up to 6 GB of memory.
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
export LEAN LEAN_PATH="$LEANLIB:$PWD/../../../tools/lean/out:$PWD/out"
printf '%s\n' Junk1 Junk2 Junk3 Junk4 | xargs -P 2 -I{} sh -c '"$LEAN" {}.lean -o out/{}.olean && echo "{}.lean checked" || exit 255'
"$LEAN" Junk.lean -o out/Junk.olean
echo "ALL CHECKED"
