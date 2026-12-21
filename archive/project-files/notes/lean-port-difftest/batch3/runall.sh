#!/bin/bash
# run batch-3 difftests one after another; logs in logs/<script>.txt.  usage: runall.sh script.py[:args] ...
cd /home/user/bbe/crosscheck/lean-ports && . /etc/profile.d/lean.sh
L=/mnt/project-files/notes/lean-port-difftest/batch3/logs
for s in "$@"; do
  n=${s%%:*}; a=""; [ "$s" != "$n" ] && a=${s#*:}
  { echo "== $n $a"; SECONDS=0; python3 $n ${a//,/ }; echo "$SECONDS s"; } > $L/${n%.py}.txt 2>&1
done
