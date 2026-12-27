#!/bin/bash
# cert/stage.sh OUT: the source folder of the longrun jobs of cert/job.sh: the needed part of the repository under
# OUT/repo, job.sh, and VERSION (a hash of all of it; a job rebuilds and re-proves when it changes).
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"; ROOT="$(cd "$HERE/../.." && pwd)"; M="$(basename "$HERE")"; OUT="$1"
rm -rf "$OUT"; mkdir -p "$OUT/repo/holdouts/$M" "$OUT/repo/tools" "$OUT/repo/scripts"
cp "$ROOT/scripts/setup-lean.sh" "$OUT/repo/scripts/"
cp -r "$ROOT/tools/lean" "$OUT/repo/tools/"; rm -rf "$OUT/repo/tools/lean/out"
for d in lean c cert; do cp -r "$HERE/$d" "$OUT/repo/holdouts/$M/"; done; rm -rf "$OUT/repo/holdouts/$M/lean/out"
cp "$HERE/cert/job.sh" "$OUT/job.sh"
( cd "$OUT" && find . -type f ! -name VERSION | LC_ALL=C sort | xargs sha256sum | sha256sum | cut -c1-16 ) > "$OUT/VERSION"
echo "staged $OUT, version $(cat "$OUT/VERSION")"
