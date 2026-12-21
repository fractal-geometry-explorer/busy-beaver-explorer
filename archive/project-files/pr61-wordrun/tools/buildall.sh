W=/tmp/cryptids/BusyBeaver/BB6/Accelerations/WordRunReduction
L=/tmp/tc/lean-4.35.0-rc4-linux/bin
mkdir -p out
one() {
  f=$1
  if [ -d $W/$f ]; then P="$(ls $W/$f/Part*.lean | sort) $W/$f.lean"; else P=$W/$f.lean; fi
  python3 extract.py out/$f.core.lean $P > out/$f.extract.log 2>&1 || { echo "FAIL-extract $f"; return; }
  python3 driver.py out/$f.core.lean out/$f.drv.lean $P > out/$f.info 2>&1
  if ! $L/lean out/$f.drv.lean -c out/$f.c > out/$f.lean.log 2>&1; then
    NOV=1 python3 driver.py out/$f.core.lean out/$f.drv.lean $P > out/$f.info 2>&1
    $L/lean out/$f.drv.lean -c out/$f.c > out/$f.lean.log 2>&1 || { echo "FAIL-lean $f"; return; }
  fi
  $L/leanc -O3 out/$f.c -o out/$f.bin > out/$f.cc.log 2>&1 && echo "OK $f $(tail -1 out/$f.info | cut -c1-30)"
}
export -f one; export W L
cd /tmp/wr && ls -d $W/M_* | xargs -n1 basename | sed 's/\.lean$//' | sort -u | xargs -P 4 -I{} bash -c 'one {}'
