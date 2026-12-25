#!/bin/bash
# Compile BigRun.lean to a native program (about a minute): bigrun.sh OUT.  Run check.sh first, it makes the .olean files.
set -e
cd "$(dirname "$0")"
out=$(realpath -m "$1"); here=$PWD; lib=$(realpath ../../../tools/lean); tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
LEAN=${LEAN:-lean}
export LEAN_PATH=$lib/out:$here/out
for f in Machine Rules Levels Macro Calls Engine BigRun; do "$LEAN" -c "$tmp/$f.c" "$f.lean" > /dev/null; done
cd "$lib"
for f in TM.lean TM/*.lean; do n=${f//\//_}; "$LEAN" -c "$tmp/lib_${n%.lean}.c" "$f" > /dev/null; done
"$(dirname "$(readlink -f "$(command -v "$LEAN")")")/leanc" -O3 -o "$out" "$tmp"/*.c
