# PRs #100, #102, #108 on one shared engine (28 November 2026)

One table, 1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC--- up to renaming/reflection, started in C (#100), D (#102), B (#108).
`T4Shared.v` = the engine body of the merged #100 file, verbatim (the three original files differ only in header,
state map, flip, start state and run_pow exponent), plus `checker k q` and `checker_src_halt`.
Each machine file: table, permState, perm_src, `cert_ok : checker k q = true` (vm_check_eq), `halt`.

Checked against busycoq BB6 70a1ffc with Coq 8.18.0 (Ubuntu apt; no native compiler):
- #108 file: full build, `Print Assumptions TM1.halt` = Closed under the global context (build-108.log).
- #100 and #102 files: built with cert_ok admitted; the only assumption is `cert_ok : checker 19 C = true` resp.
  `checker 20 D = true`. That is the same evaluation as `run_ok` in the original files, which were fully compiled here
  earlier with Coq 8.20.1 (15,528 s and 49,618 s; external.json). A full vm rebuild (about 4 h and 14 h single
  evaluations) cannot fit a 2-hour longrun chunk; the longrun jobs *-t4shared-coq were stopped for that reason.
- Not proposed upstream: needs the person's approval (public post on ccz181078/busycoq).
`build_one.sh`: the longrun build script (works, but only for evaluations under ~100 min).
