#!/bin/bash
# Build one thin machine file on T4Shared.v against busycoq BB6 70a1ffc; write RESULT on success.
# usage: build_one.sh M_xxx.v      (run by longrun in the job's src/; $LR_CKPT holds RESULT)
set -u
T=$1; SRC=$(pwd)
[ -f "$LR_CKPT/RESULT" ] && exit 0
echo "waiting: coqc on $T (no checkpoints, a single compile)" > "$LR_CKPT/PROGRESS.tmp" && mv "$LR_CKPT/PROGRESS.tmp" "$LR_CKPT/PROGRESS"
command -v coqc >/dev/null || { apt-get update -qq && apt-get install -y -qq coq >/dev/null; } || exit 2
W=$HOME/t4work-$LR_JOB
if [ ! -f "$W/verify/Makefile" ]; then
  rm -rf "$W"; mkdir -p "$W" && cd "$W" && git init -q && \
  git fetch -q --depth 1 https://github.com/ccz181078/busycoq 70a1ffc91672e4ff51d1c9be6dd19d87117263b1 && git checkout -q FETCH_HEAD || exit 2
fi
cd "$W/verify" || exit 2
cp "$SRC/T4Shared.v" "$SRC/$T" .
F=$(awk '/^ALLVFILES/{f=1} f{print} f&&!/\\$/{exit}' Makefile | sed 's/ALLVFILES :=//; s/\\//g')
rm -f .CM.d CM; coq_makefile -Q . BusyCoq -o CM $F T4Shared.v "$T" >/dev/null 2>&1
make -f CM -j2 T4Shared.vo > build-deps.log 2>&1 || { tail -20 build-deps.log; exit 2; }
start=$(date +%s)
make -f CM "${T%.v}.vo" > build.log 2>&1 || { tail -20 build.log; exit 2; }
{ echo "file: $T"; echo "busycoq BB6: 70a1ffc91672e4ff51d1c9be6dd19d87117263b1"; coqc --version | head -1; echo "seconds: $(( $(date +%s) - start ))"; grep -A3 "Closed under\|Axioms" build.log; sha256sum "$SRC/T4Shared.v" "$SRC/$T"; } > "$LR_CKPT/RESULT.tmp"
grep -q "Closed under the global context" build.log || { cat "$LR_CKPT/RESULT.tmp"; exit 2; }
mv "$LR_CKPT/RESULT.tmp" "$LR_CKPT/RESULT"; exit 0
