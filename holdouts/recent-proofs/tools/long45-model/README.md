# Eqv_Long45 model screen (13 December 2026)

`screen45.py LIST HOLDOUTS_DIR [PROCS]` checks every machine in LIST (lines ending in a machine name) for busycoq's
`Eqv_Long45.v` stack machine `f`: both directions, both frame encodings (`0 1^(n+1)` or `1 0^(n+1)` per stack entry)
and every assignment of machine states to `call`, `scan`, `test`, `ret`. A machine passes if one `f` step is a run of
the machine (or a halt where `f` says None) on 60 random configurations, within 400 steps each.
Result on the 608 list: only the Eqv_Long45 pair. See [`../../outside-proofs-dec13.md`](../../outside-proofs-dec13.md).
