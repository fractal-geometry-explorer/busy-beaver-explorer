# OD2 engine extracted to OCaml (15 Dec 2026)
Build: busycoq origin/BB6 verify/ (coq820 switch): make Individual62.vo Longitudinal.vo ES_v2.vo Helper.vo; copy
pr82-engine/OD2.v, coqc OD2.v, coqc Ext.v (Extraction to od2.ml). Patch od2.ml: `type int = Stdlib.Int.t`,
`Uint63.of_int` -> `(fun x->x)`. Then `ocamlfind ocamlopt -package zarith -linkpkg od2.mli od2.ml drv.ml -o drv`.
drv N A [e]: print fast states from step A (e: only when L is empty = head at top end). drv2 N: raw episodes.
3M fast steps in 35 s (full print) / 5 s (raw episodes). Engine phase start = our phases.jsonl tape (mirrored, 1^(2n+1)00 = D(n)).
