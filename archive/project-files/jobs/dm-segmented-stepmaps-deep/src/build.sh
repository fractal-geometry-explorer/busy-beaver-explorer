#!/bin/bash
# build native step-map runners; needs Lean 4.35.0-rc4 (GitHub release zip) at $LEANBIN
LEANBIN=${LEANBIN:-/opt/lean/lean-4.35.0-rc4-linux/bin}
if [ ! -x $LEANBIN/lean ]; then
  mkdir -p /opt/lean && cd /opt/lean && curl -sSfL -o /tmp/lean.zip https://github.com/leanprover/lean4/releases/download/v4.35.0-rc4/lean-4.35.0-rc4-linux.zip && unzip -qo /tmp/lean.zip && rm /tmp/lean.zip; cd - >/dev/null
fi
set -e
for f in m*.lean; do b=${f%.lean}; [ -x $b.exe ] && continue; $LEANBIN/lean -c $b.c $f; $LEANBIN/leanc -O3 $b.c -o $b.exe; rm -f $b.c; done
