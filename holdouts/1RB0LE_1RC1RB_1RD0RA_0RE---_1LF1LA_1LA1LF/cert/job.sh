#!/bin/bash
# cert/job.sh J: longrun program for the segment theorems of the certificate (see CERT_PLAN.md).
# Does the segments i with i % 4 == J, i = 0..15 (list steps i*15728640 .. (i+1)*15728640, the last to 245194932):
#   second hints with c/pv.cpp (checked against the c/jump.cpp checkpoint at the end of the segment),
#   packed boundary states with cert/canon.py, then the Lean theorem seg_A by native_decide.
# Results in $LR_CKPT: h2_A.bin, S<A>.olean, S<A>.log.  Everything else is rebuilt on a fresh machine.
# The job's src/ holds a copy of the needed part of the repository (cert/stage.sh) and VERSION, a hash of it.
set -u
J=$1; SRC="$(pwd)"; W=/home/user/certwork; M=1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF
CK="${LR_CKPT:-$W/ckpt$J}"; mkdir -p "$W" "$CK"
REPO="$SRC/repo"; [ -d "$REPO" ] || REPO="$SRC"    # longrun copies the contents of repo/ straight into src/
say(){ echo "$(date -u +%H:%M:%S) $*"; echo "job $J: $*" > "$CK/PROGRESS.tmp"; mv "$CK/PROGRESS.tmp" "$CK/PROGRESS"; }
(
  flock 9
  if [ ! -f "$W/built.stamp" ] || [ "$(cat "$W/built.stamp")" != "$(cat "$SRC/VERSION")" ]; then
    echo "building in $W"
    [ -x /opt/lean-4.34.0/bin/lean ] || bash "$REPO/scripts/setup-lean.sh" || exit 1
    rm -rf "$W/repo" "$W/nat" "$W"/seg*; mkdir -p "$W/repo"; cp -r "$REPO/scripts" "$REPO/tools" "$REPO/holdouts" "$W/repo/"; find "$W/repo" -name "*.sh" -exec chmod +x {} +
    . /etc/profile.d/lean.sh
    LEAN_CACHE=off "$W/repo/holdouts/$M/lean/check.sh" > "$W/check.log" 2>&1 || { tail -5 "$W/check.log"; exit 1; }
    "$W/repo/holdouts/$M/cert/build.sh" "$W/nat" || exit 1
    ( cd "$W/repo/holdouts/$M/c" && g++ -O3 -march=native -fopenmp -o "$W/jump" jump.cpp && g++ -O3 -march=native -o "$W/pv" pv.cpp ) || exit 1
    cat "$SRC/VERSION" > "$W/built.stamp"
  fi
  mkdir -p "$W/nh"; cd "$W/nh"; prev=""; pk=0
  for k in $(seq 1 15) END; do
    if [ $k = END ]; then b=245194932; else b=$((k*15728640)); fi
    if [ ! -f ck_$b.bin ] || [ ! -f h_$pk.bin ]; then
      echo "jump to $b"
      START=E LB=12 HINT=h_$pk.bin.tmp "$W/jump" run $b ck_$b.bin.tmp $prev > log_$b.txt 2>&1
      rc=$?; if [ $rc != 0 ] && [ $k != END ]; then echo "jump failed ($rc)"; exit 1; fi
      [ $k = END ] && [ -f ck_$b.bin.tmp.fail ] && mv ck_$b.bin.tmp.fail ck_$b.bin.tmp
      mv h_$pk.bin.tmp h_$pk.bin; mv ck_$b.bin.tmp ck_$b.bin
    fi
    prev=ck_$b.bin; pk=$b
  done
) 9> /tmp/certbuild.lock || { echo "setup failed"; exit 1; }
. /etc/profile.d/lean.sh
V="$(cat "$SRC/VERSION")"
D="$W/data"; mkdir -p "$D" "$W/seg$J/out"
export LEAN_PATH="$LEANLIB:$W/repo/tools/lean/out:$W/repo/holdouts/$M/lean/out:$W/seg$J/out"
for i in $(seq 0 15); do
  [ $((i%4)) = "$J" ] || continue
  A=$((i*15728640)); if [ $i = 15 ]; then B=245194932; else B=$(((i+1)*15728640)); fi
  # a result counts only if it was proved with these sources (the version line of its log)
  [ -f "$CK/S$A.olean" ] && grep -q "^cert version $V\$" "$CK/S$A.log" && continue
  if [ ! -f "$CK/h2_$A.bin" ]; then
    say "segment $A: second hints"
    PV_PER=131072 PV_D=524288 PV_STEPS=1024 PV_MT=128 PV_MX=4096 HINT2="$W/seg$J/h2.tmp" EXPECT="$W/nh/ck_$B.bin" \
      "$W/pv" run $([ $A = 0 ] && echo E || echo "$W/nh/ck_$A.bin") $B "$W/nh/h_$A.bin" > "$W/seg$J/pv_$A.log" 2>&1
    rc=$?; tail -3 "$W/seg$J/pv_$A.log"
    # the last segment ends where astep fails (exit 10): the state there is compared with the checkpoint all the same
    if [ $rc != 0 ] && ! { [ $i = 15 ] && grep -q "IDENTICAL state" "$W/seg$J/pv_$A.log"; }; then echo "pv failed ($rc)"; exit 3; fi
    cp "$W/seg$J/h2.tmp" "$CK/h2_$A.bin.tmp" && mv "$CK/h2_$A.bin.tmp" "$CK/h2_$A.bin"
  fi
  say "segment $A: packed states"
  for X in $A $B; do [ $X = 0 ] || [ -f "$D/c_$X.st" ] || python3 "$W/repo/holdouts/$M/cert/canon.py" "$W/nh/ck_$X.bin" "$D/c_$X.$J" 512 || exit 3
    [ $X = 0 ] || [ -f "$D/c_$X.st" ] || { mv "$D/c_$X.$J.u" "$D/c_$X.u"; mv "$D/c_$X.$J.s" "$D/c_$X.s"; mv "$D/c_$X.$J.st" "$D/c_$X.st"; }; done
  ln -sf "$W/nh/h_$A.bin" "$D/h_$A.bin"; cp "$CK/h2_$A.bin" "$D/h2_$A.bin"
  python3 "$W/repo/holdouts/$M/cert/gen.py" "$D" "$W/seg$J/lean" $A $B || exit 3
  cd "$W/seg$J/lean"
  for X in $A $B; do "$LEAN" B$X.lean -o ../out/B$X.olean || exit 3; done
  say "segment $A: Lean theorem seg_$A"
  t0=$(date +%s)
  "$LEAN" --load-dynlib="$W/nat/libcert.so" S$A.lean -o ../out/S$A.olean > "$W/seg$J/S$A.log" 2>&1; rc=$?
  { echo "cert version $V"; echo "lean exit $rc after $(( $(date +%s) - t0 )) s"; cat "$W/seg$J/S$A.log"; sha256sum S$A.lean B$A.lean B$B.lean "$D/h_$A.bin" "$D/h2_$A.bin"; } > "$CK/S$A.log.tmp"; mv "$CK/S$A.log.tmp" "$CK/S$A.log"
  if [ $rc != 0 ]; then head -20 "$W/seg$J/S$A.log"; echo "Lean failed on segment $A"; exit 3; fi
  cp ../out/S$A.olean "$CK/S$A.olean.tmp" && mv "$CK/S$A.olean.tmp" "$CK/S$A.olean"
  say "segment $A done"
  cd "$SRC"
done
say "all segments of job $J done"
exit 0
