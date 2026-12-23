# Few-slot Collatz constants

Tools for finding short constants for the fixed-width Collatz slot machines of the draft *A proposed L-hardness
proof for Collatz prediction* (19 December 2026): blocks `(k, s, C)` that move a token between the slots of
`X_i = b_i + 3^{a_i} H` (Appendix B), pairs of such blocks that can sit under one input bit, and the compilation of
Barrington-style programs into a single integer x whose `F(x) = T^{bitlength(x)}(x) mod 2` is the program's answer.

The target, the efficiency measures, the pilot results and the proposed searches are in [`PLAN.md`](PLAN.md).
Headline from the pilot: on 5 slots every Barrington instruction (a 5-cycle difference) is available at 27 steps or
fewer (26 with anchor 2), and random programs compile at about 24 steps per instruction; the draft's own
fixed-width blocks give a controlled instruction only at 116 steps on 12 slots.

```sh
python3 collatz-fewslot/test_fewslot.py                       # validation, about 15 s (builds scan.c with gcc)
python3 collatz-fewslot/search.py run --n 5 --anchor 1 --k 14-24 --s band5 --max-window 5e7 --out results/x.jsonl
python3 collatz-fewslot/analyze.py results/x.jsonl            # per-k summary; --library writes a compact file
python3 collatz-fewslot/compile.py collatz-fewslot/results/n5_c1_lib.jsonl --random 20
```

Complete lists and optimality (PLAN.md section 9): `exact.py` with `rscan.c` enumerates every block of a given
length by its residue mod 2^k, which is far cheaper than scanning C. On `X_i = 1 + 3^i H`, 27 steps per Barrington
instruction is optimal for 5 slots, 33 for 6 and 39 for 7; among offsets in {1, 2}^5, 26 is optimal.

```sh
python3 collatz-fewslot/exact.py run --n 5 --k 1-30 --out results/exact/x.jsonl   # every block, about 1 core-minute
python3 collatz-fewslot/exact.py table collatz-fewslot/results/exact/w*.jsonl
```

`scan.c` can also be run by hand: `scan n k s lo hi [-b b0,b1,...] [-a a0,a1,...] [-x]` (see its header).
`search.py` builds it to `/tmp/fewslot-scan` (override with `FEWSLOT_SCAN`). `widths.py` prints the per-width
measures, and `compile.compile_dp` is the exact compiler over frames and changing slot forms (PLAN.md sections 7 and 8).

`sweep.py` and `multiform.py` run complete sweeps over slot forms and over blocks that change the form
(PLAN.md section 10): on 5 slots a Barrington instruction costs at most 25 steps on one form and 24 with two
alternating forms.
