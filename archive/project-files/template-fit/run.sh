#!/bin/bash
. /mnt/project-files/pr60-run/natenv.sh
cd /home/user/fw/verify
while pgrep -f "make -f Makefile.mine" >/dev/null; do sleep 10; done
# build template dependencies needed by the jobs (template files themselves are not required: jobs are full copies)
ulimit -s unlimited
run1() {
  id=$1; s=$(date +%s)
  if timeout 1800 coqc -Q . BusyCoq -Q ./BigInt BigInt $id.v > /home/user/work/tx/$id.log 2>&1; then r=OK; else r=FAIL; fi
  echo "$id $r $(( $(date +%s)-s ))s" >> /home/user/work/tx/results.txt
}
export -f run1
cat /home/user/work/tx/todo.txt | xargs -P 4 -n 1 bash -c 'run1 "$0"'
echo ALLDONE >> /home/user/work/tx/results.txt
