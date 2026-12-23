#!/bin/sh
# Build PR 82's fast engine for this machine (OD2.v) as an OCaml program.
# usage: sh build.sh /path/to/busycoq-BB6/verify   (needs Coq 8.20 and ocamlfind + zarith, see notes on installing Coq)
# Then: ./rules N      tag each of the first N fast steps with the PR 82 rule it applies
#       ./nearmiss N   list the raw-step contexts where state C reads 0 with a 1 next to it (one cell from a halt)
#       ./topsim ...   the top-end-only simulator and its closed-set screens (see the header of topsim.ml)
#       ./edges N      the top-end visits of the first N fast steps (input for zone_rules.py)
set -e
V=$1; H=$(cd "$(dirname "$0")" && pwd); B=$(mktemp -d)
cp "$H/OD2.v" "$V/"
(cd "$V" && make -f Makefile.coq Individual62.vo Longitudinal.vo ES_v2.vo Helper.vo >/dev/null && coqc -Q . BusyCoq OD2.v)
cp "$H/Ext.v" "$B/" && (cd "$B" && coqc -Q "$V" BusyCoq Ext.v 2>/dev/null)
cd "$B"
# the extracted file names PrimInt63 values that the engine never uses
sed -i 's/^type int (\* AXIOM TO BE REALIZED \*)/type int = Stdlib.Int.t/' od2.ml od2.mli
sed -i 's/Uint63\.of_int/(fun x->x)/g' od2.ml
ocamlfind ocamlopt -c od2.mli od2.ml
cp "$H/topsim_common.ml" "$H/topsim.ml" . && ocamlfind ocamlopt -package zarith,unix -linkpkg od2.cmx topsim_common.ml topsim.ml -o "$H/topsim"
ocamlfind ocamlopt -package zarith,unix -linkpkg od2.cmx topsim_common.cmx "$H/hunt.ml" -o "$H/hunt"   # long halt hunt with checkpoints
for p in rules nearmiss edges; do
  cp "$H/$p.ml" . && ocamlfind ocamlopt -package zarith -linkpkg od2.cmx $p.ml -o "$H/$p"
done
echo "built $H/rules, $H/nearmiss, $H/edges and $H/topsim"
