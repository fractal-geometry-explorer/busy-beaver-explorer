# Installing Coq 8.20.1 on a thread machine (9 Dec 2026, about 6 minutes)

opam.ocaml.org is blocked by the proxy (403), so use the opam repository from GitHub and pin the two packages
whose sources are not on GitHub releases:

    sudo apt-get install -y opam libgmp-dev
    git clone -q --depth 1 https://github.com/ocaml/opam-repository /tmp/opam-repo
    opam init -y --disable-sandboxing --bare default /tmp/opam-repo
    opam switch create coq820 ocaml-system -y        # Ubuntu 24.04 system OCaml 4.14.1
    eval $(opam env --switch=coq820)
    opam pin add -y -n zarith "git+https://github.com/ocaml/Zarith#release-1.14"
    opam pin add -y -n ocamlfind.1.9.8 "git+https://github.com/ocaml/ocamlfind#findlib-1.9.8"
    opam install -y -j4 coq-core.8.20.1 coq-stdlib.8.20.1

Then in busycoq/verify: `make Makefile.coq; make -j4 -f Makefile.coq ES_v2.vo BinaryCounter_v2.vo SimplTape.vo Individual62.vo` (13 s).
