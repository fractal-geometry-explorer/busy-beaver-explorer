# Negative-results matrix

Machine x technique x outcome for every machine of the 608 list, filled from the sweep logs, so that a new sweep can
check what has already been tried (and to what size) before it runs. Page:
[`pages/holdouts/negative-results.html`](../../pages/holdouts/negative-results.html), data:
[`pages/holdouts/negative-results.json`](../../pages/holdouts/negative-results.json).

```
python3 holdouts/negative_results/extract.py   # logs kept in the project's shared folder -> extracts/*.tsv
python3 holdouts/negative_results/build.py     # repository logs + extracts -> JSON and page
```

Outcome classes: `closed` (decided it), `nothing` (searched its whole stated space, no proof), `halt` (abstraction
reaches a halt at every setting tried), `limit` (stopped at a budget, inconclusive), `depth` (simulation only, no halt
to the stated depth), `candidate` (a screen flagged it). No entry means the technique was not run on that machine.

## Sources (23 techniques, 4 December 2026)
| family | techniques | log |
|---|---|---|
| standard deciders | cyclers 2e9, backward reasoning, n-gram CPS, RepWL | `deciders_rerun/results.json` (257 unfamilied machines) |
| | late translated cyclers to 1e13 | `recent-proofs/late-cycler-sweep/results_1e13.tsv`, `lowtier.tsv` |
| | FAR with mxdys's action lists | `extracts/far_rerun.tsv` (from `far-rerun/shard_*/state.json`) |
| closed languages | SAT closed tape languages | `satctl.json` |
| | token-tape FAR | `notes/tokfar-20261204.md`: one outcome for every machine open on 4 Dec (no per-machine log) |
| | contract SAT | `extracts/contractsat.tsv` (from `contractsat/screen-n8-w12.tsv`) |
| | token grammar, return shape | `recent-proofs/followup/token-grammar-sweep.tsv`, `return-shape-sweep.txt` |
| | remainder shields (modrle 1-3) | `extracts/modrle.tsv` (from `remainder-shields/sweep{1,2,3}.txt`) |
| structural screens | whole-tape translated cycles, iterated quick simulation | `recent-proofs/followup/globcycle-sweep.tsv`, `iqs-sweep.tsv` |
| | crossing sequences (xseq) | `extracts/xseq.tsv` (from `notes/xseq-screen-608-20261203.txt`, `xseq-bounded-open-20261203.txt`) |
| acceleration | rleaccel.cpp, auto mode, back symbol, affine rules, Collatz rules, order splits, checked rsim, deepest claim | `recent-proofs/followup/*-sweep.tsv`, `accel_runs.json` |

Notes on reading it:
- The two IQS "formal inductive proofs" (1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA--- and
  1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---) are false halts of its abstraction (iterated-quick-sim.md), recorded as `halt`.
- FAR with mxdys's lists tried only a few dozen of 29,860 actions per machine, so it is `limit`, not `nothing`.
- The xseq "candidate" list is a screen (crossing sequences that look closed at 1e8 steps), not a result.

## Not yet included
Sweeps whose per-machine output is not in a parseable log yet: weighted FAR (never run here), the frontier-window
decider (`fwdec-20261127`), closed-set sweeps (`closedsets/`, `f01-closedset-sweep/`), lap-carry transducers
(`lap-carry-screen.tsv`, 257 machines), backward windows, the motif sample, and the fuzz screen. To add one, write a
function with the `@tech(...)` decorator in `build.py` (or an extractor in `extract.py`) that returns
`{machine: (class, detail)}`.
