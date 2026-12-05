# Morphic-tape detector

Looks for tapes that are images or fixed points of a substitution (D0L systems) at the moments the tape grows.
Results and method: [`holdouts/recent-proofs/followup/morphic.md`](../../holdouts/recent-proofs/followup/morphic.md).

| file | what it does |
|---|---|
| `msnap.c` | `msnap MACHINE MAXSTEPS LMAX`: the whole tape at every record moment (head enters a new cell), with state and side |
| `rec.py` | `profile` counts factors that occur 3 or more times; `uprof` counts length-n factors present in every window of 30·n cells (uniform recurrence) |
| `sweep.py` | `sweep.py LIST OUT.jsonl`: runs `msnap` on a list of machines and stores snapshots of candidates (`$MORPH_SNAPS`, default `/tmp/morph/snaps`) |
| `upass.py` | recurrence profiles of the stored candidates |
| `solve.py` | budgeted search for σ with v = P σ(u) Q (or σ(u) a prefix of v) |
| `detect.py` | fixed-point and phase-pair search on one machine, in five views of the tape |
| `drun.py` | `detect.py` over a list, 4 at a time |
| `validate.py` | keeps pair hits whose σ iterates to a later snapshot, and rejects σ that only copies a periodic bulk |
| `selftest.py` | positive controls (Thue-Morse, Fibonacci) |
