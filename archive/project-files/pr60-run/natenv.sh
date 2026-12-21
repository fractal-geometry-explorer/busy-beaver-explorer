C=/nix/store/d4fx1306cl2s9rfxm2avl0pr9ylkhm5m-coq-8.20.1
O=/nix/store/gb06ygpj4a0binvb2i92k20hzz1fl6w0-ocaml-4.14.5
F=/nix/store/c8m3w962mpi4nhb2bl7zk4xnqxhq53ln-ocaml4.14.5-findlib-1.9.8
Z=/nix/store/cwdmgyxipaj6clwzsrz8m9prl8wqvcbq-ocaml4.14.5-zarith-1.14
export PATH=$C/bin:$O/bin:$F/bin:$PATH
export OCAMLPATH=$C/lib/ocaml/4.14.5/site-lib:$Z/lib/ocaml/4.14.5/site-lib:$F/lib/ocaml/4.14.5/site-lib
export OCAMLFIND_DESTDIR=/tmp
