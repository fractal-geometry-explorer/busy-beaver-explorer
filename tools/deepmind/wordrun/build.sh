#!/bin/bash
# Build an oracle binary for every DeepMind word-run reduction (cryptids BusyBeaver/BB6/Accelerations/WordRunReduction).
# usage: CRYPTIDS=/path/to/cryptids LEANBIN=/path/to/lean-4.35.0-rc4-linux/bin WROUT=out ./build.sh
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
W=$CRYPTIDS/BusyBeaver/BB6/Accelerations/WordRunReduction
WROUT=${WROUT:-/tmp/wordrun-out}  # outside any lake project
mkdir -p "$WROUT"; WROUT=$(cd "$WROUT" && pwd)
export LEAN=$LEANBIN/lean WROUT W HERE LEANBIN
# lean refuses files outside the lake root it finds from the working directory, so work inside $WROUT
cd "$WROUT"
# 1. the computable part of Common.lean, on top of prelude.lean
PRELUDE=$HERE/prelude.lean python3 "$HERE/extract.py" "$WROUT/prelude2.lean" "$W/Common.lean" > /dev/null
one() {
  f=$1
  if [ -d "$W/$f" ]; then P="$(ls $W/$f/Part*.lean | sort) $W/$f.lean"; else P=$W/$f.lean; fi
  python3 "$HERE/extract.py" "$WROUT/$f.core.lean" $P > "$WROUT/$f.extract.log" 2>&1 || { echo "FAIL-extract $f"; return; }
  python3 "$HERE/driver.py" "$WROUT/$f.core.lean" "$WROUT/$f.drv.lean" $P > "$WROUT/$f.info" 2>&1
  if ! "$LEAN" "$f.drv.lean" -c "$f.c" > "$WROUT/$f.lean.log" 2>&1; then
    NOV=1 python3 "$HERE/driver.py" "$WROUT/$f.core.lean" "$WROUT/$f.drv.lean" $P > "$WROUT/$f.info" 2>&1
    "$LEAN" "$f.drv.lean" -c "$f.c" > "$WROUT/$f.lean.log" 2>&1 || { echo "FAIL-lean $f"; return; }
  fi
  "$LEANBIN/leanc" -O3 "$WROUT/$f.c" -o "$WROUT/$f.bin" > "$WROUT/$f.cc.log" 2>&1 && echo "OK $f"
}
export -f one
ls -d $W/M_* | xargs -n1 basename | sed 's/\.lean$//' | sort -u | xargs -P 4 -I{} bash -c 'one {}'
python3 "$HERE/witcheck.py"
