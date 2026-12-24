#!/bin/bash
# Build DeepMind's 19 one-sided word-stack reductions (google-deepmind/cryptids PR 109, head 3392f63) with a
# halts-iff map appended to each, and print the axioms of every appended theorem.
# Usage: tools/deepmind/onesided-pr109/build.sh [workdir]   (default /tmp/dm109). About 25 min on 4 cores with
# the Mathlib cache (cache.mathlib.org); needs the Lean v4.35.0-rc4 toolchain (see tools/deepmind/build.sh).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
W=${1:-/tmp/dm109}; mkdir -p "$W"; cd "$W"
source ~/.elan/env
if [ ! -d cryptids ]; then
  git init -q cryptids && git -C cryptids remote add origin https://github.com/google-deepmind/cryptids.git
fi
cd cryptids
git fetch -q --depth=1 origin 3392f63f6c7e9e53bcc7142db57a3b1d9ee4b55a
git checkout -q -f FETCH_HEAD
lake exe cache get
# probed.json (witness names read off each goal proof by Lean, `append.py probe`) is kept, so only `final` runs.
python3 "$HERE/append.py" final $(cat "$HERE/goalfiles.txt")
lake build $(cat "$HERE/targets.txt") 2>&1 | tee build.log | grep -E "^error|depends on axioms|Build completed" || true
grep -B1 -A3 "depends on axioms" build.log | grep -v "longLine" > axioms.log || true
echo "axiom report: $W/cryptids/axioms.log"
