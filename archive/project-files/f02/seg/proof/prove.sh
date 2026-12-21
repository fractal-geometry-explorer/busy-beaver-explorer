#!/bin/bash
# prove.sh NAME... : compile the given modules (in order) unless their .olean exists; oleans are kept on the shared mount
D=/mnt/project-files/f02/seg/proof; cd $D
export LEAN_PATH=/opt/lean-4.34.0/lib/lean:/home/user/busy-beaver-explorer/tools/lean/out:$D/out
for f in "$@"; do
  [ -s out/$f.olean ] && continue
  if lean --load-dynlib=$D/out/seg.so $f.lean -o /tmp/$f.olean > out/$f.log 2>&1; then cp /tmp/$f.olean out/$f.olean; echo "$f OK $(date +%T)" >> prove.log; else echo "$f FAILED $(date +%T)" >> prove.log; fi
done
