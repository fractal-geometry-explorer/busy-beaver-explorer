#!/bin/bash
# usage: bash run.sh ID [ID ...]      e.g. bash run.sh 14 15 16 17
# Checks the Coq segments J<ID> (one per core, all at once) of the halting proof of
# 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC and writes, for each, results/Jnnn.res ("Jnnn rc=.. secs=..";
# rc=0 means Coq accepted the segment lemma) and results/Jnnn.vo. About 30 minutes per segment.
set -u
K=$(cd "$(dirname "$0")" && pwd); W=${WORK:-/tmp/coqjobs2}; MD=M_1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_HHH0RC
COQ=/nix/store/d4fx1306cl2s9rfxm2avl0pr9ylkhm5m-coq-8.20.1
OCAML=/nix/store/gb06ygpj4a0binvb2i92k20hzz1fl6w0-ocaml-4.14.5
FIND=/nix/store/r8i531x08c7vvniid68l4a5fly1f7fb4-ocaml5.5.2-findlib-1.9.8
# the exact Coq build (native compiler) and OCaml that Check.vo was made with, from the shared binary cache
nix-store --realise $COQ $OCAML $FIND --option substituters "file://$K/cache https://cache.nixos.org" \
  --option require-sigs false > /dev/null || { echo "could not fetch the Coq build"; exit 1; }
export PATH=$OCAML/bin:$FIND/bin:$PATH
mkdir -p "$W/verify/$MD/.coq-native"
cp "$K/verify/$MD/Check.v" "$K/verify/$MD/Check.vo" "$W/verify/$MD/"
cp "$K/verify/$MD/.coq-native/"* "$W/verify/$MD/.coq-native/"
one() { j=$(printf "J%03d" $((10#$1))); echo "$(date -u +%FT%TZ) $(hostname)" > "$K/results/$j.start"; cp "$K/verify/$MD/$j.v" "$W/verify/$MD/"; st=$(date +%s)
  (cd "$W/verify" && $COQ/bin/coqc -native-compiler yes -Q . BusyCoq $MD/$j.v > "$W/$j.out" 2>&1); rc=$?
  [ $rc = 0 ] && cp "$W/verify/$MD/$j.vo" "$K/results/$j.vo"
  echo "$j rc=$rc secs=$(( $(date +%s)-st )) host=$(hostname)" > "$K/results/$j.res"
  [ $rc = 0 ] || tail -20 "$W/$j.out" > "$K/results/$j.err"; }
for id in "$@"; do one "$id" & done; wait
for id in "$@"; do cat "$K/results/$(printf "J%03d" $((10#$id))).res"; done
