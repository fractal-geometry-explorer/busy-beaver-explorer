#!/bin/bash
# cert/build.sh OUTDIR: compile the Lean modules of the certificate to native code.
# Gives OUTDIR/libcert.so (for `lean --load-dynlib`) and OUTDIR/certmain (the test driver of lean/CertMain.lean).
# Needs lean/check.sh to have been run (the .olean files), LEAN and LEANLIB as set by /etc/profile.d/lean.sh.
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"; T="$(cd "$HERE/../../tools/lean" && pwd)"; OUT="$1"; mkdir -p "$OUT/c"
BIN="$(dirname "$LEAN")"; export LEAN_PATH="$LEANLIB:$T/out:$HERE/lean/out"
( cd "$T" && for f in TM/*.lean TM.lean; do n="${f%.lean}"; "$LEAN" -c "$OUT/c/${n//\//_}.c" "$f" -o /dev/null >/dev/null 2>&1 || { echo "failed: $f"; exit 1; }; done )
( cd "$HERE/lean" && for n in Machine Pascal Absorb Wall Crossing End Race Start HaltCert FarFirst Series Bits Trunc Block Pack Retile Seg Chain Tail CertIO CertMain; do
    "$LEAN" -c "$OUT/c/$n.c" "$n.lean" -o /dev/null >/dev/null 2>&1 || { echo "failed: $n"; exit 1; }; done )
cd "$OUT/c"
"$BIN/leanc" -O3 -o ../certmain *.c
rm -f CertMain.c
"$BIN/leanc" -shared -O3 -DLEAN_EXPORTING -o ../libcert.so *.c
echo built "$OUT/certmain" "$OUT/libcert.so"
