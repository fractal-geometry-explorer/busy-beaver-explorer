# Long49 port tools (12 December 2026)

Used in [`../../outside-proofs-dec12b.md`](../../outside-proofs-dec12b.md).

- `screen49.py [holdout-list]`: for every machine in the list (default: the project's `BB6_holdouts_608.txt`), every
  entry state, exit state and direction, checks five side-call laws of busycoq's `Long49.v` (the call enters `01`
  from the left and returns leaving `10`): x3 → x4 → x5 → d0 x3, t = `1010` passing one call as two, and a digit
  increment. Prints machines with at least 4 of 5.
- `call.py MACHINE WORD [K]`: K side calls on a right half-tape word, Long49's convention (enter in B, return in C).
- `xform.py MACHINE MIRROR IN OUT`: renames states (and mirrors if MIRROR is 1) so the call enters in B and returns in C.
- `admit_loop.py FILE.v`: compiles a Coq file in busycoq's `verify/` (needs `coqc` and the built libraries), and
  replaces the proof of each lemma that fails by `Admitted.` until the file compiles; prints the list. Used with
  `Long49.v` after substituting another table into `Definition tm`.

Example (the sibling):

    N=$(python3 xform.py 1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA--- 0 B D)
    sed "s/1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---/$N/" Long49.v > L49s.v   # in busycoq/verify at b9846f0
    python3 admit_loop.py L49s.v      # admits init, nested, add_O3, osc_add, small_OQ
