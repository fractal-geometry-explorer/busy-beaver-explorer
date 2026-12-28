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

## Sources (34 techniques, 24 December 2026)
| family | techniques | log |
|---|---|---|
| standard deciders | cyclers 2e9, backward reasoning, n-gram CPS, RepWL | `deciders_rerun/results.json` (257 unfamilied machines) |
| | late translated cyclers to 1e13 | `recent-proofs/late-cycler-sweep/results_1e13.tsv`, `lowtier.tsv` |
| | FAR with mxdys's action lists | `extracts/far_rerun.tsv` (from `far-rerun/shard_*/state.json`) |
| closed languages | SAT closed tape languages | `satctl.json` |
| | token-tape FAR | `notes/tokfar-20261204.md`: one outcome for every machine open on 4 Dec (no per-machine log) |
| | contract SAT | `extracts/contractsat.tsv` (from `contractsat/screen-n8-w12.tsv`) |
| | FAR with an automaton learned from halting behaviour (24 Dec) | `extracts/nerodefar.tsv` (`tools/c/nerodefar.cpp`) |
| | token grammar, return shape | `recent-proofs/followup/token-grammar-sweep.tsv`, `return-shape-sweep.txt` |
| | remainder shields (modrle 1-3) | `extracts/modrle.tsv` (from `remainder-shields/sweep{1,2,3}.txt`) |
| | ARMC FAR generator at larger sizes (7 Dec) | `extracts/armc_big.tsv` (from `notes/armc-big-open-20261207-results.txt`) |
| | closed blockjump jumps (6 Dec) | `extracts/closedjump.tsv` (from `lead26-closedjump/holdouts_blank_pass2.jsonl`, `holdouts_fail_reasons.jsonl`) |
| structural screens | whole-tape translated cycles, iterated quick simulation | `recent-proofs/followup/globcycle-sweep.tsv`, `iqs-sweep.tsv` |
| | crossing sequences (xseq) | `extracts/xseq.tsv` (from `notes/xseq-screen-608-20261203.txt`, `xseq-bounded-open-20261203.txt`) |
| | morphic tapes, with the 6 Dec widened pass on 47 candidates | `extracts/morphic.tsv` (from `morphic-detector/all.jsonl`, `item28/cand.txt`) |
| | cellular-automaton fits of the bulk (5 Dec) | `tools/cafit/results-20261205.jsonl` |
| reduced maps | halting preimages, exact and widened (4 Dec); residue invariants by absfix on 37 maps (6 Dec) | `tools/hpre/summary.json`, `tools/hpre/modscreen.json` |
| acceleration | blockjump, 120 s per machine (6 Dec) | `tools/py/blockjump/sweep.tsv` |
| | rleaccel.cpp, auto mode, back symbol, affine rules, Collatz rules, order splits, checked rsim, deepest claim | `recent-proofs/followup/*-sweep.tsv`, `accel_runs.json` |
| | direct runs to 10^12 steps on 8-cell blocks (24 Dec), for the least-touched machines with no deeper run | `least-touched-audit/depth-1e12.tsv` (`tools/c/bytesim.c`) |

Notes on reading it:
- The two IQS "formal inductive proofs" (1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA--- and
  1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---) are false halts of its abstraction (iterated-quick-sim.md), recorded as `halt`.
- FAR with mxdys's lists tried only a few dozen of 29,860 actions per machine, so it is `limit`, not `nothing`.
- ARMC (7 Dec) is `halt` where both configurations stopped at halt-cut (the abstraction admits a configuration that
  halts within D steps), `limit` where at least one stopped at time, state cap or timeout. 0 of 496 closed.
- absfix is `halt` where none of the machine's abstractions closed and more reached the halt than timed out, `limit`
  where time-outs were the majority; none of the 3,170 abstractions closed.
- A CA fit is a `candidate`: it gives the bulk rule (proved in Lean for all 19), but halting is decided at the ends.
- closedjump also found no certificate at the jump ends of the blockjump sweep (469 machines with recorded tapes); that
  pass has no per-machine log, so the rows show the blank-tape pass only.
- The xseq "candidate" list is a screen (crossing sequences that look closed at 1e8 steps), not a result.

- behaviour_ctl (27 Dec, `tools/c/behaviour_ctl.cpp`) puts a stretch of tape in a class by how it reacts when the head enters it, and explores only
  configurations that are reached. 0 of the 453 machines open then closed, at four settings with up to 800,000 configurations each (depth 1 to 3, last 1 to 8
  cells): an abstract halt, or the limit. Controls: 0 of 454 halting machines wrongly proved, but also 0 of 100 solved non-halting ones proved (nine settings).
  Longest tries, for `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`: up to 90 million configurations, still growing. The left parts of its real tapes
  have few behaviours (9, 68, 177, 335 at depth 1 to 4 in 2.4·10^8 steps, two entry states), but the closed set does not stay with them. No per-machine log.
- histctl (27 Dec, `tools/c/histctl.cpp`): n-gram closed sets where each cell also counts its visits (all of them mod 2 to 8, or those of one state
  or one table entry mod 2) on top of its last 0 to 10 visits, windows 1 to 6, warm start of 10^5 steps. 0 of 575 machines closed: 194,626 runs reach an abstract halt, 94,503 stop at
  60,000 configurations or 0.5 s. In 158 machines the real run makes only a few hundred to 7,000 different histories of 14 visits, hardly any new ones after 10^6 steps
  (`extracts/cell-histories.tsv`). Up to 7 larger settings each there (up to 14 visits, windows up to 14, 2 million configurations, 4 s) close only
  `1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF`, which is solved. So few histories per cell is not enough: what is missing is how
  histories far apart on the tape go together. Controls: 0 of 100 halting machines closed, 40 of 40 random ones that ran 1,500 steps.
- histpair and histcegar (27 Dec, `tools/c/histpair.cpp`, `tools/c/histcegar.cpp`) link distant cells. histpair reads each half of the tape with a finite automaton over
  cell histories (counts mod 2 to 6, the last 1 to 16 different or unusual cells) behind an exact window of 1 to 7 cells, up to 920 settings. On the 158 machines of
  `extracts/cell-histories.tsv` 219,667 runs reach an abstract halt and 17,167 stop at 60,000 configurations or 0.4 s. histcegar lets
  the window grow only where the closed set leaves the real run. On the same 158 with 5, 8 and 12 visits, up to 14 s and 600,000 configurations, only the solved
  `1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF` closes (in seconds, also with 5 or 6 visits). 84 of them with 110 s and 2 million configurations, and the other 417
  machines with 8 visits and 11 s: none closes, the windows keep growing (up to 67 cells). All these runs end at a limit, so they are no proof
  that no such set exists. Controls for both: 0 of 100 halting machines closed, 40 of 40 random ones that ran 1,500 steps.
- histcegar overnight (28 Dec, `tools/c/histcegar_long.cpp`, `extracts/histcegar-long.tsv`): 20 machines, 100 minutes each, up to 20 million configurations. Picked by a
  5-second trial of 574 machines as those whose closed set leaves the real run least often. None closes. 14 end at the time limit, 6 at the size limit. Sizes and windows (15 to 131 cells)
  grew to the end without levelling off; the solved control machine closes at 13 cells. In 18 of the 20 one halting configuration is left, but that is also so for most
  machines after 5 seconds, so it does not mean nearly solved. More time alone does not look promising.
- nerodefar (24 Dec) guesses the automaton from halting tests on short words and then checks it, so it can prove but not
  refute. 0 of 608 closed: most pass 1,500 classes at test words of 2 to 5 cells; on 50 machines the classes were
  still finite at 8 cells, and 16 of those were run on to 13 cells before time ran out. As a control it proves two easy
  non-halting machines and claims none of 45 random halting ones.

## Not yet included
Sweeps whose per-machine output is not in a parseable log yet: weighted FAR (never run here), the frontier-window
decider (`fwdec-20261127`), closed-set sweeps (`closedsets/`, `f01-closedset-sweep/`), lap-carry transducers
(`lap-carry-screen.tsv`, 257 machines), backward windows, the motif sample, and the fuzz screen. To add one, write a
function with the `@tech(...)` decorator in `build.py` (or an extractor in `extract.py`) that returns
`{machine: (class, detail)}`.
