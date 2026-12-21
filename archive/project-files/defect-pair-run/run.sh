#!/bin/bash
# long run of the defect pair engine; resumes from ck.txt if present. Writes locally, copies checkpoints here.
D=/mnt/project-files/defect-pair-run
W=/tmp/defect-pair-run; mkdir -p $W; cd $W
cp $D/toksim . ; chmod +x toksim
if [ -f $D/ck.txt ]; then cp $D/ck.txt ck.txt; cp $D/rec.bin rec.bin 2>/dev/null; K=$(head -1 ck.txt); truncate -s $(( (K-5)*16 )) rec.bin; export TOKSIM_RESUME=ck.txt; fi
export TOKSIM_CKPT=ck.txt TOKSIM_CKPT_EVERY=50000
./toksim 2000000 10000 -1 rec.bin >> $D/out.txt 2>&1 &
P=$!
while kill -0 $P 2>/dev/null; do sleep 60; if [ ck.txt -nt $D/ck.txt ] || [ ! -f $D/ck.txt ]; then [ -f ck.txt ] && cp ck.txt $D/ck.txt.new && cp rec.bin $D/rec.bin.new && mv $D/ck.txt.new $D/ck.txt && mv $D/rec.bin.new $D/rec.bin; fi; done
cp rec.bin $D/rec.bin
