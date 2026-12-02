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

## Follow-up: the back symbol and a block-size probe in `rleaccel_rec.py`

Both ideas are now in our tools. `rleaccel.BackMacro` is the back-symbol macro machine on k-blocks (combined state
q·2^k + the block behind the head; a transition runs the 2k cells of the back block and the block ahead). It has the
same interface as `Macro`, so the run-length simulators use it unchanged: `rleaccel_rec.py MACHINE 2b`. `K = auto`
runs K = 1..6 with and without it for a quarter of the time and continues the run that got furthest. Tests:
`tools/tests/test_rleaccel_rec.py` compares tape, state, head position and step count with a direct run (9 machines,
K = 1, 2, 3, 6, to 3·10^5 steps), and the BB(5) champion halts at 47,176,870 steps at K = 1, 2, 3. The six runs
below were checked the same way to 5·10^6 steps at their K, and each one reproduces exactly with `--macro`.

**Sweep of the 608 holdouts** (`backsymbol-sweep.tsv`; longrun jobs `holdouts-backsymbol-sweep-0..3`; 30 s each, of
which 8 s is the probe): no halt and no non-halting verdict. The probe picked the back symbol for 502 of 608 machines.
In the probe, the best back-symbol run beat the best plain one by more than a factor of 10 in steps on 499 machines,
and lost by that much on 98. After 30 s, 89 machines are past 10^100 steps and 59 past 10^1000. The largest
gains are on machines whose plain runs stall near 10^300 to 10^600 and that now reach 10^17,000 to 10^35,000 (e.g.
`1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---`: 10^35,467).

Of the 128 machines with an accelerated-run claim (`holdouts/accel_runs.json`), the run is now further on these six,
whose claims were replaced:

| machine | before | now (30 s) |
|---|---|---|
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | 6.56·10^16 (rleaccel.cpp, K 4, 600 s) | 3.99·10^6276 (K 4, back) |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | 1.07·10^16 (rleaccel.cpp, K 2, 600 s) | 10^3921 (K 6, back) |
| `1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC` | 10^154 | 10^456 (K 2, back) |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | 10^89 | 10^117 (K 3, back) |
| `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | 10^10.6 | 10^15.1 (K 2, back) |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | 10^11.3 | 10^15.6 (K 2, back) |

The second machine is the one Iterated-Quick-Sim said halts at step 492.

## Follow-up: sound motif compression (`rleaccel_motif.py`)

`tools/py/bbtools/rleaccel_motif.py` adds IQS-style motif compression to `rleaccel_rec`, built so that it cannot
make the fault above. A tape symbol may now be a *word*, any cell string up to 12 cells wide, next to the K-blocks.
A word is a block like any other. Its transition is computed by running the base machine on its cells until the
head leaves (`MotifMacro.trans`), and a run w^n that the head crosses without changing state is one chain step.
Words are made by *folding*, which only re-chunks cells that are concretely on the tape: entries next to a run
[w, c] that spell w become [w, c + 1], and symbols nearest the head that read u^r (r ≥ 3, u not one repeated
symbol) become [u, r]. Folding runs after every macro step in the concrete run and in the symbolic replay that
proves a cycle rule (a 5-line `fold_tapes` hook in `RecSim.try_prove`). It reads only the top W − 1 entries, so it
sees the same entries in the proof window as in the run. Nothing about a word is inferred, so the soundness argument
for K-blocks carries over unchanged: the tape is always a concatenation of blocks, the head is always at a block
boundary, and every macro step is an exact run of the base machine. Only the plain macro machine is supported (no
back symbol).

**Checks.** `tools/tests/test_rleaccel_motif.py` compares state, tape, head position and step count with a direct
run (to 3·10^5 steps; both IQS false-halt machines, three holdouts where words form early, K = 1, 2, 3, three folding
settings; BB(5) halts at 47,176,870). A C direct run checked 54 further runs exactly, up to 3·10^9 steps, with up to
4·10^5 folds each. Among them, `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` and
`1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` (the two IQS false halts) run without a halt past 2.3·10^9 steps at
K = 1 and 3·10^9 at K = 2.

**Reach** (`motif-sample.tsv`: every tenth of the 608 holdouts, 61 machines, 5 s per run, log10 of steps reached;
`plain` = `RecSim`, `m` = motif, `mP` = words cut to their primitive root, `mPS` = also splitting a lone word on top
back into K-blocks, the default). Motifs help most at K = 1, where no block grid is imposed: 17 of 61 machines get more
than 10 times further (up to 10^4 times, e.g. `1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA` 10^6.3 → 10^10.3,
`1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD` 10^8.3 → 10^11.7). At K = 2 and 3 they rarely help. Folding costs about
1.3 to 1.6 times the time per macro step, so on machines whose run grows exponentially with time (the runs that
reach 10^1000 and beyond) it loses ground. No run gave a halt or non-halt verdict. Use it as one more setting next to
the K and back-symbol probe:
`python3 tools/py/bbtools/rleaccel_motif.py MACHINE [K] [SECONDS] [MAXW]`.
