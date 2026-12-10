#!/bin/bash
# Extract the accelerated stepper `stepB` of busycoq PR 144 (Alex Havrilla, DeepMind) to OCaml and run it.
# Needs Coq 8.20.1 with OCaml and zarith (notes/coq-install.md) and git access to github.com/ccz181078/busycoq.
# Only the computational part of the file (its lines 15-2043: datatypes, stepB, runB_N) is extracted; the
# soundness proof is in the PR itself, which we compiled separately (see ../README.md).
set -e
cd "$(dirname "$0")"
W=${WORK:-/tmp/extract144}; mkdir -p $W
if [ ! -f $W/p144.v ]; then
  git -C $W init -q 2>/dev/null || true
  git -C $W fetch -q https://github.com/ccz181078/busycoq refs/pull/144/head
  git -C $W show FETCH_HEAD:verify/M_1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RDHHH.v > $W/p144.v
fi
sha256sum $W/p144.v
{ echo 'From Coq Require Import Bool List PeanoNat NArith PArith Lia Streams String.'
  echo 'Import ListNotations.'
  echo 'Local Open Scope bool_scope.'
  echo 'Local Open Scope N_scope.'
  sed -n 15,2043p $W/p144.v
  echo 'Require Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZBigInt.'
  echo 'Extraction Language OCaml.'
  echo 'Extraction "s144.ml" stepB runB_N is_halt_bstate BInit0.'
} > $W/S144.v
cp trace.ml final.ml $W/
cd $W && coqc S144.v
ocamlfind ocamlopt -O3 -package zarith -linkpkg s144.mli s144.ml trace.ml -o trace144
ocamlfind ocamlopt -O3 -package zarith -linkpkg s144.mli s144.ml final.ml -o final144
./final144
