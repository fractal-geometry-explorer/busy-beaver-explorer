#!/bin/bash
# usage: run_slice.sh FIRST LAST [PAR]   runs jobs JFIRST..JLAST (3-digit), PAR at a time (default nproc)
# Writes results/Jnnn.res with "Jnnn rc=.. secs=.." ; rc=0 means the segment lemma was checked by Coq.
set -u
K=$(cd "$(dirname "$0")" && pwd); W=${WORK:-/tmp/coqjobs}; MD=M_1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_HHH0RC
mkdir -p "$W"; cp -r "$K/verify" "$W/"; cp "$K/coqnat.nix" "$W/"
cd "$W"; [ -x coqnat-out/bin/coqc ] || nix build --impure -f coqnat.nix -o coqnat-out
C="$W/coqnat-out/bin/coqc"; ENV="nix shell nixpkgs#ocaml-ng.ocamlPackages_4_14.ocaml nixpkgs#ocamlPackages.findlib -c"
cd "$W/verify"; $ENV $C -native-compiler yes -Q . BusyCoq $MD/Check.v
one() { j=$(printf "J%03d" $1); st=$(date +%s)
  $ENV $C -native-compiler yes -Q . BusyCoq $MD/$j.v > "$W/$j.out" 2>&1; rc=$?
  echo "$j rc=$rc secs=$(( $(date +%s)-st ))" > "$K/results/$j.res"; }
export -f one; export W K MD C ENV
seq $1 $2 | xargs -P ${3:-$(nproc)} -I{} bash -c 'one {}'
