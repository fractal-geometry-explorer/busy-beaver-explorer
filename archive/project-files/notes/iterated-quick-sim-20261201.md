# Iterated-Quick-Sim on the holdouts (1 Dec 2026)

[rorogamin/Iterated-Quick-Sim](https://github.com/rorogamin/Iterated-Quick-Sim) (v1.0.22, commit `8119718`) is a fork
of Shawn and Terry Ligocki's `Quick_Sim` (Python). It keeps Ligocki's macro machine (blocks of n cells, a
back-symbol macro machine, run-length "chain" steps over repeated blocks) and his proof system (Diff / General /
Iterated rules proved by symbolic replay), and adds:

- **Level-ω and Level-(ω+1) rules**: a family of rules R_k whose level grows with a counter or a repeated motif is
  closed under induction on k (an Ackermann step), and a loop over those (iterated Ackermann). This is what lets it
  run BB(5,3), BB(3,5), BB(3,6) and the Green machines to their halt in under a second.
- **Motif RLE** (on by default in the CLI): repeated multi-block words `(A B C)^N` are run-length coded as one
  block, so a period that does not match the block size is still compressed.
- **Auto block size**: a short probe (≤ 2,000 loops) at n = 1, 2, 3, 4, 6, 8, scored by decided / ω rules / growth.
- JSON certificates and a verifier (`verify_cert.py`) that replays the run with the same simulator.

Every non-halting verdict it can give is Ligocki's old `INF_REPEAT` (a proved rule that applies forever) or a
chain/macro step that runs off forever. The new levels only speed up runs and prove halts.

## Results

**Sweep of the 608 holdouts** (heuristic mode, all levels on, auto block size, 50,000 loops or 8 s each;
`iqs-sweep.tsv`): no non-halting verdict, no ω or ω+1 rule found on any machine (all tier 0), and two halts, both
false:

| machine | IQS says | direct run |
|---|---|---|
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | undefined transition at step 492, 16 ones, `FORMAL_INDUCTIVE_PROOF` | no halt in 10^7 steps |
| `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` | undefined transition after 440 loops, 21 ones, `FORMAL_INDUCTIVE_PROOF` | no halt in 10^7 steps |

Both come from motif RLE: with `--no-motif-rle` the same runs continue. They hold under `--strict-proven`, and
`verify_cert.py --strict-replay --require-formal` accepts the exported certificate (rc 0): the verifier replays the
run with the same motif-RLE simulator, so it cannot catch a fault there. In the first machine the run agrees with a
direct run (ones count) until about step 455 and is wrong by step 461, after the motif rule
`(1 0)^j (0) B> (1 0)^k → j+1, k−1` (6 steps per iteration) is applied 11 times. Repro:

```sh
cd Code && python3 -O Iterated_Quick_Sim.py 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA--- -n 1 --strict-proven
```

So **an IQS halt or certificate is not evidence on its own**; any result from it needs a check by an independent
simulator.

**Motif RLE elsewhere** (`iqs-motif-check.txt`, 40 random holdouts, 10 s each, with and without motif RLE, ones
count checked against a direct C run wherever the step count was under 5·10^9): no other mismatch in the 27 checked
runs. With motif RLE the run got less far in 38 of 40 (slightly further in the other two). Outside the sample, one large gain:
`1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` (10^10.3 steps in 60 s against 1.3·10^7 without; checked exactly at
1.79·10^9 steps).

**Against our `rleaccel_rec.py`** (30 s each, IQS with `--no-motif-rle`, ours at block size 2 unless noted):

| machine | IQS | rleaccel_rec |
|---|---|---|
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | 10^16166 | 10^21584 |
| `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` | 10^26726 | 10^34537 |
| `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---` | 10^6975 (auto picked n = 6) | 10^7.2; 10^6326 at K = 6 in 20 s |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | 10^12102 | 10^11.2 (10^11 at every K from 1 to 6) |

The last row is due to the back-symbol macro machine, not to the ω levels. At `--iterated-level=base` (Ligocki's
plain linear rules), n = 2, IQS reaches 10^4884 steps in 10 s with the back symbol and 1.7·10^9 with `--no-backsymbol`.

## What carries over

- Nothing decides a holdout. The ω machinery is for Ackermann-type halters, and none of the 608 shows that shape.
- **Back-symbol macro machine**: the head carries the cell it just left, so a sweep that turns at a block edge does
  not break a run. This is the one idea our accelerators lack that changed a result here (10^11 → 10^12102 on
  `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA`). Ligocki's `Quick_Sim` already has it (the collatz triage quotes
  Quick_Sim runs), so to reach a machine far out, run plain `Quick_Sim` or IQS with `--no-motif-rle` next to
  `rleaccel_rec`/`regaccel`.
- **Block-size probe**: choosing K by a short probe would have found K = 6 for `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---`.
  Our tools take K by hand.
- **Motif RLE** helps rarely and has the soundness fault above. Don't use it without an independent check.
