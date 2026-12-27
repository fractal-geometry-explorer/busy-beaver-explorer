#!/bin/bash
# cert/final.sh W CK [CK ...]: the final theorem of the certificate, `H58953.halts : HaltsFromBlank`.
#   W   work folder of cert/job.sh (its copy of the repository with the checked Lean modules, nh/ with the jump
#       checkpoints and hints, data/ with the packed boundary states)
#   CK  folders holding the segment results S<A>.olean and S<A>.log of cert/job.sh (the jobs' checkpoint folders)
# Regenerates every boundary module and Final.lean (cert/gen.py), checks that the segment theorems were proved about
# the same module texts (sha256 lines of the S<A>.log files), compiles lean/Tail.lean and the last-stretch evaluation,
# and has Lean check Final.lean.  CERT_VERSION=<the jobs' VERSION>: also require that version line in every log.  Writes W/final/final.log; exit 0 means the theorem was accepted.
set -e
M=1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF
HERE="$(cd "$(dirname "$0")/.." && pwd)"; W="$1"; shift
. /etc/profile.d/lean.sh
F="$W/final"; D="$W/data"; mkdir -p "$F/out" "$F/lean" "$D"
XS="0"; PAIRS=""
for i in $(seq 0 15); do A=$((i*15728640)); if [ $i = 15 ]; then B=245194932; else B=$(((i+1)*15728640)); fi; XS="$XS $B"; PAIRS="$PAIRS $A $B"; done
for X in $XS; do [ $X = 0 ] || [ -f "$D/c_$X.st" ] || python3 "$HERE/cert/canon.py" "$W/nh/ck_$X.bin" "$D/c_$X" 512; done
for i in $(seq 0 15); do A=$((i*15728640)); ln -sf "$W/nh/h_$A.bin" "$D/h_$A.bin"
  for c in "$@"; do [ -f "$c/h2_$A.bin" ] && cp "$c/h2_$A.bin" "$D/h2_$A.bin"; done; done
python3 "$HERE/cert/gen.py" "$D" "$F/lean" $PAIRS
python3 "$HERE/cert/gen.py" "$D" "$F/lean" final $XS
export LEAN_PATH="$LEANLIB:$W/repo/tools/lean/out:$W/repo/holdouts/$M/lean/out:$F/out"
cd "$F/lean"
for i in $(seq 0 15); do A=$((i*15728640))
  ok=0; for c in "$@"; do if [ -f "$c/S$A.olean" ]; then
      for f in S$A.lean B$A.lean; do grep -q "^$(sha256sum $f | cut -d' ' -f1)  $f" "$c/S$A.log" || { echo "module text differs from the one proved: $f"; exit 4; }; done
      [ -z "${CERT_VERSION:-}" ] || grep -q "^cert version $CERT_VERSION\$" "$c/S$A.log" || { echo "S$A.log is from other sources"; exit 4; }
      grep -q "^lean exit 0 " "$c/S$A.log" || { echo "S$A.log does not report success"; exit 4; }
      cp "$c/S$A.olean" "$F/out/S$A.olean"; ok=1; fi; done
  [ $ok = 1 ] || { echo "no result for segment $A"; exit 5; }
done
for X in $XS; do [ -f "$F/out/B$X.olean" ] || "$LEAN" B$X.lean -o ../out/B$X.olean; done
[ -f "$W/repo/holdouts/$M/lean/out/Tail.olean" ] || "$LEAN" "$HERE/lean/Tail.lean" -o "$F/out/Tail.olean"
[ -f "$W/natF/libcert.so" ] || bash "$HERE/cert/build.sh" "$W/natF"
t0=$(date +%s)
"$LEAN" --load-dynlib="$W/natF/libcert.so" Final.lean -o ../out/Final.olean > "$F/final.out" 2>&1; rc=$?
{ echo "lean exit $rc after $(( $(date +%s) - t0 )) s"; cat "$F/final.out"; sha256sum Final.lean B245194932.lean; } > "$F/final.log"
cat "$F/final.log"
exit $rc
