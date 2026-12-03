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

## Follow-up: the back symbol and the probe in `rleaccel.cpp`

`tools/c/rleaccel.cpp` now has the back-symbol macro machine (`K` with a trailing `b`), `K = auto` (K = 1..6 with
and without it, `--probe` seconds each, round robin, then the furthest run continues) and `--seconds`. It is the
same algorithm as `rleaccel.py` (no recursive rules) with 64-bit counts, so it stops with OVERFLOW near 10^37 steps,
but where that is enough it is much faster: 2·10^6 macro steps at K = 4 with the back symbol took 0.23 s and 0.28 s
on two holdouts, against 6.4 s and 5.7 s for `rleaccel.py` and 7.6 s and 39 s for `rleaccel_rec.py`. A jump that
would pass the 64-bit limits is no longer made, so an OVERFLOW run reports the exact state before it.
Tests (`tools/tests/test_rleaccel_cpp.py`): macro count, step count and width equal `rleaccel.Sim` with and without
the back symbol (8 machines); the tape, state and head position equal a direct `tmrun` run cell for cell (275
comparisons: 8 machines, K = 1..6, with and without the back symbol, up to 3·10^7 steps); BB(5) halts at exactly
47,176,870 steps at K = 1..6 with and without the back symbol, and with `auto`.

**Sweep of the 608 holdouts** (`rleaccel-cpp-sweep.tsv`): `auto`, 0.5 s probe per setting, 15 s per machine. No
halt and no non-halting verdict; 99 machines reach the 64-bit ceiling (about 10^37) within 15 s. Then the 62
machines whose accelerated-run claim (`holdouts/accel_runs.json`) is below 10^37.5 ran 240 s each (3 s probe per
setting): again no halt and no verdict.

**Records.** On 47 of those 62 machines the run is now at least twice as deep, and their claims were replaced
(5 of them now end at the 64-bit ceiling). Each new record was checked three ways: (1) rerun with the fixed K
and macro count, it gives exactly the same step count; (2) at macro counts 1,000, 3,000, 9,000, ... while the run
is below 3·10^8 steps, the tape, state and head position equal a direct `tmrun` run cell for cell (222 comparisons,
no mismatch); (3) `rleaccel_rec.py` (separate Python code with recursive rules) at the same K, for 150 s: no halt
as far as it got (it passed the new record on one machine; on the others Python is too slow to reach it).

| machine | before | now |
|---|---|---|
| `1RB1LC_1LA1RF_0RD1RD_0RA0LE_1LA0LE_0RC---` | 10^15.07 (rleaccel.cpp, K 6) | 10^37.54 (K 6, back) |
| `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` | 10^25.34 (rleaccel_reprobe.py) | 10^37.34 (K 2, back) |
| `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE` | 10^28.41 (rleaccel_rec.py, K 2) | 10^37.43 (K 2, back) |
| `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` | 10^28.38 (rleaccel_rec.py, K 2) | 10^37.25 (K 2, back) |
| `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` | 10^15.22 (rleaccel.cpp, K 4) | 10^22.93 (K 4, back) |
| `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` | 10^30.48 (rleaccel.cpp, K 2) | 10^36.21 (K 2) |
| `1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC---` | 10^11.75 (Quick_Sim) | 10^17.17 (K 4, back) |
| `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` | 10^18.05 (rleaccel_rec.py, K 2, back) | 10^23.41 (K 2, back) |
| `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` | 10^17.55 (rleaccel_rec.py, K 4, back) | 10^22.80 (K 4, back) |
| `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | 10^17.93 (rleaccel_rec.py, K 2, back) | 10^23.13 (K 2, back) |
| `1RB0RC_0LC0LE_1RA0RD_1LB1RF_1LC1LB_0RA---` | 10^11.12 (rleaccel_reprobe.py) | 10^16.30 (K 4, back) |
| `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` | 10^18.44 (rleaccel_rec.py, K 3, back) | 10^23.45 (K 3, back) |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | 10^18.61 (rleaccel_reprobe.py) | 10^23.21 (K 2, back) |
| `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` | 10^12.54 (rleaccel.cpp, K 4) | 10^16.81 (K 4, back) |
| `1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD` | 10^12.58 (rleaccel.cpp, K 4) | 10^16.78 (K 4, back) |
| `1RB0LA_0RC0LE_0RD1RC_1LD1RE_1LA1RF_---0RB` | 10^11.28 (rleaccel.cpp, K 6) | 10^15.43 (K 3, back) |
| `1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---` | 10^12.85 (rleaccel.cpp, K 4) | 10^16.93 (K 4, back) |
| `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` | 10^12.52 (rleaccel.cpp, K 6) | 10^16.43 (K 6, back) |
| `1RB0RD_1RC0RA_0LA0LE_1LC1RF_1LA1LC_0RB---` | 10^11.35 (Quick_Sim) | 10^15.23 (K 4, back) |
| `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` | 10^12.52 (rleaccel.cpp, K 6) | 10^16.40 (K 6, back) |
| `1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---` | 10^25.03 (rleaccel_reprobe.py) | 10^28.44 (K 6, back) |
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | 10^10.62 (rleaccel.cpp, K 4) | 10^13.71 (K 6, back) |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | 10^10.82 (rleaccel.cpp, K 4) | 10^13.74 (K 4, back) |
| `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` | 10^15.07 (rleaccel.cpp, K 6) | 10^17.51 (K 6, back) |
| `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD` | 10^15.07 (rleaccel.cpp, K 6) | 10^17.51 (K 6, back) |
| `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` | 10^8.62 (rleaccel.cpp, K 6) | 10^10.81 (K 6, back) |
| `1RB0LD_0RC---_0LD0RF_1LE1LD_0LA0RD_0RB1RA` | 10^10.30 (rleaccel.cpp, K 4) | 10^12.41 (K 4, back) |
| `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC` | 10^10.11 (rleaccel.cpp, K 6) | 10^12.21 (K 6) |
| `1RB0LF_1LC0RD_1LA1LC_---0RE_0RB1RA_1LC1LF` | 10^10.33 (rleaccel.cpp, K 4) | 10^12.31 (K 4, back) |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | 10^8.12 (rleaccel.cpp, K 6) | 10^10.09 (K 6, back) |
| `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD` | 10^8.10 (rleaccel.cpp, K 6) | 10^9.96 (K 6, back) |
| `1RB1LB_1RC0RD_0LA1RE_0RF1LC_1LA0RB_---1LC` | 10^14.93 (rleaccel.cpp, K 4) | 10^16.67 (K 4, back) |
| `1RB0LE_1RC1RE_0RD1RC_1LA0LB_1LF0RB_---1LD` | 10^16.11 (rleaccel.cpp, K 4) | 10^17.84 (K 4, back) |
| `1RB0LA_1LC0RD_0LD1LA_1LF0RE_1LB1RE_1RD---` | 10^14.69 (rleaccel.cpp, K 6) | 10^16.34 (K 6, back) |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | 10^11.15 (rleaccel.cpp, K 6) | 10^12.63 (K 6, back) |
| `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` | 10^15.38 (rleaccel.cpp, K 4) | 10^16.80 (K 4, back) |
| `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF` | 10^20.97 (rleaccel.cpp, K 2) | 10^22.29 (K 1, back) |
| `1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RF---_0RA0RF` | 10^15.63 (rleaccel.cpp, K 2) | 10^16.61 (K 4, back) |
| `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | 10^22.99 (rleaccel.cpp, K 2) | 10^23.86 (K 2, back) |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | 10^22.82 (rleaccel.cpp, K 2) | 10^23.63 (K 2, back) |
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | 10^22.55 (rleaccel.cpp, K 2) | 10^23.33 (K 2, back) |
| `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC` | 10^13.63 (rleaccel.cpp, K 6) | 10^14.25 (K 6, back) |
| `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` | 10^22.52 (rleaccel.cpp, K 2) | 10^23.13 (K 1) |
| `1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---` | 10^10.76 (rleaccel.cpp, K 6) | 10^11.13 (K 6, back) |
| `1RB---_0RC0RD_1LD1RB_0LE0LC_1RA0LF_1LD1LE` | 10^23.50 (rleaccel.cpp, K 2) | 10^23.86 (K 2, back) |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | 10^16.08 (rleaccel.cpp, K 4) | 10^16.42 (K 4, back) |
| `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC` | 10^22.42 (rleaccel.cpp, K 4) | 10^22.76 (K 4, back) |

On 11 of these machines another method (region-memo accelerator, checked accelerated simulator, a map of the machine's cycles) already gives a deeper bound, so there only the accelerated-run line moved; on the other 36 the new run is the deepest known bound.

## Follow-up: 128-bit run lengths and 256-bit step counts in `rleaccel.cpp`

The 64-bit ceiling is gone. Run lengths are now 128-bit and the step count is a 256-bit integer; the program stops
with OVERFLOW only when a run length would pass 2^100 or the step count 2^250 (about 1.8·10^75). The cycle-jump
arithmetic (k·sc + Σ sa·(k·x + k(k−1)/2·δ)) is done exactly in 256 bits, with every product bounded by bit lengths
first, and a jump that would pass a limit is still not made, so an OVERFLOW run reports the exact state before it.
The hot loop is as fast as before (20 million macro steps: 3.2 s old, 3.2 s new; 3.0 s and 3.1 s at K = 4 with the
back symbol; identical step counts). Checkpoints are written in a new format (`RLE3`); the old formats still load.

On machines whose counts grow exponentially the ceiling moves from about 10^37.5 to about 10^61 (the 2^100 run-length
limit is reached first). Checks:

- `tools/tests/test_rleaccel_cpp.py` has a new test, `test_past_old_ceiling`: three runs that stopped near 10^37 now
  stop with OVERFLOW above 10^60, and macro count, step count and width equal `rleaccel.Sim` exactly at that point,
  while one more macro step in Python passes 2^100 or 2^250. The test file now runs in CI.
- Twenty of the 101 settings that hit the old ceiling in the 608-holdout sweep were rerun for 10 s: every one now
  goes on (18 to OVERFLOW between 10^60.5 and 10^62.5, two polynomial ones simply further), and `rleaccel.Sim`
  gives the same step count and width at the same macro count (at the OVERFLOW point itself when it is at most
  100,000 macro steps, 12 of them).

**Reruns.** Of the machines that hit the old ceiling, most already have deeper bounds from `rleaccel_rec.py` or
`rleaccel.py` (Python big integers). Five open machines did not, and ran again (600 s, same K):

| machine | before | now |
|---|---|---|
| `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD` | 2.35·10^17 (rleaccel.cpp, K 6) | 5.14·10^61 (K 6, back; OVERFLOW after 8 s, equal to `rleaccel.Sim` at that macro count) |
| `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` | 10^36.21 (K 2) | 10^41.91 (K 2) |
| `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` | 10^37.34 (K 2, back) | 10^40.77 (K 2, back) |
| `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE` | 10^37.43 (K 2, back) | 10^38.21 (K 2, back) |
| `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` | 10^37.25 (K 2, back) | 10^38.20 (K 2, back) |

No halt and no non-halting verdict. Each of the four 600-second runs was repeated at its fixed macro count and gave
the same step count. The four polynomial machines are now limited by time, not by the integer width.

## Follow-up: the back window in `rleaccel.cpp`

`rleaccel.cpp` now takes `K bW` (e.g. `6b2`, W = 2..4): the head carries the W blocks behind it, as
`rleaccel.BackMacro(m, K, W)` (see `backwindow.md`), and `auto2` adds W = 2 to the probe. When W·K > 12 the
transition table is a hash map instead of an array. Tests: macro count, step count and width equal `rleaccel.Sim`
for W = 2 and 3 on the 8 test machines; tape, state and head equal direct `tmrun` runs cell for cell for W = 2 and 3
wherever (W+1)·K ≤ 18; BB(5) halts at 47,176,870 steps for every K and W = 0..3, and with `auto2`.

It gives no new records. The machines that the window helps most in Python grow exponentially and pass the
10^61 ceiling at once (`1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` at K 6, W 2: OVERFLOW after 0.09 s; the Python
runs with recursive rules reach 10^21747). On the three K = 5 machines where W = 2 helped in Python, 60 s at
W = 2 reach 10^21.4 to 10^22.1 (against 10^15.5 to 10^16.1 with one block), still below their Quick_Sim runs
(10^33 to 10^37).
