# build1.sh NAME TABLE [validate-src-table]: build engine NAME in /tmp/t4v/eng/NAME
set -e
export PATH=/tmp/t4v/coq/bin:/tmp/t4v/ocaml/bin:/tmp/t4v/ocaml-1/bin:$PATH
export OCAMLPATH=/tmp/t4v/ocaml-1/lib/ocaml/4.14.5/site-lib:/tmp/t4v/ocaml/lib/ocaml
N=$1; T=$2; VT=${3:-$2}
D=/tmp/t4v/eng/$N; mkdir -p $D; cd /tmp/t4v/eng
python3 mkeng2.py engineW.v $D/T4C.v $T "\"$T\"" extraW.v
cp ExtT4C.v $D/
cd $D
coqc -R /tmp/t4v/bc/verify BusyCoq -R . BusyCoq T4C.v
coqc -R /tmp/t4v/bc/verify BusyCoq -R . BusyCoq ExtT4C.v
sed -i '1i module Uint63 = struct let of_int (x:int) = x end' t4ceng.ml
sed -i '1i module Uint63 : sig val of_int : int -> int end' t4ceng.mli
sed -i 's/^type int (\* AXIOM TO BE REALIZED \*)/type int = Stdlib.Int.t/' t4ceng.ml t4ceng.mli
for d in run validate peek; do
  sed "s/^let src = .*/let src = \"$VT\"/" /tmp/t4v/eng/$d.ml > $d.ml
  ocamlfind ocamlopt -O3 -package unix -linkpkg t4ceng.mli t4ceng.ml $d.ml -o $d 2>&1 | grep -v -i warn | head -5 || true
done
ls -la run validate peek
