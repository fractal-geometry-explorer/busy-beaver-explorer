export PATH=/tmp/t4v/coq/bin:/tmp/t4v/ocaml/bin:/tmp/t4v/ocaml-1/bin:$PATH
export OCAMLPATH=/tmp/t4v/ocaml-1/lib/ocaml/4.14.5/site-lib:/tmp/t4v/ocaml/lib/ocaml
cd /tmp/t4v/eng/$1; VT=$2
for d in run validate peek $3; do
  sed "s/^let src = .*/let src = \"$VT\"/" /tmp/t4v/eng/$d.ml > $d.ml
  ocamlfind ocamlopt -O3 -package unix -linkpkg t4ceng.mli t4ceng.ml $d.ml -o $d 2>&1 | grep -i error
done
