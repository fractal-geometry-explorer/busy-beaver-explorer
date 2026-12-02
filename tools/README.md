# Shared tools

Machine-agnostic tooling for studying a two-symbol Turing machine, pulled out of the code written for the holdout in
[`../bb6-holdout`](../bb6-holdout) (which keeps its own copies and is unchanged). Each machine's folder uses these
as they are and keeps only what is about its own machine.

| path | what it is | came from |
|---|---|---|
| `lean/TM/Basic.lean` | the semantics of any machine (`δ` a parameter): stream tapes, `step`, `steps`, `steps_seq`, `steps_halt`, `Halts`, and the shift-rule lemmas `cross_r`, `cross_l` | `bb6-holdout/lean/BB6/Basic.lean`, `Cycles.lean` |
| `lean/TM/Fin.lean` | a list simulator proved to agree with `steps` (`FCfg.steps_eq`), so bounded runs from blank tape become `decide +kernel` or `native_decide` goals (`blank_runs`, `blank_reaches`, `blank_halts`) | new |
| `lean/TM/CTL.lean` | closed tape languages: an automaton on each side of the head and a set of abstract configurations, a closure test run by `decide`, and its soundness: every configuration of the run is covered (`reach`), so a set with no halt proves the machine never halts (`not_halts`) and one whose halts have blank tape after the head confines halting to the right edge (`halt_tail_blank`, `no_double_zero`) | new |
| `lean/check.sh` | compile the library, then a machine's files, with plain `lean` (no Lake) | `bb6-holdout/lean/check.sh` |
| `py/bbtools/leangen.py` | the Lean definition of a machine, generated from its text form | new |
| `py/bbtools/symtm.py` | symbolic simulation with repeats and unknown context, shift rules found automatically (optionally after re-bracketing a repeat next to the head, `rotate=True`, proved with `TM.rep_rotate`), and **Lean proofs written from the trace** (`prove`) | `bb6-holdout/rec/symtm.py`, `lean/gen_rules.py` |
| `py/bbtools/symframe.py` | the runs of `symtm.prove` with **framed Lean proofs** (`prove_framed`): each piece (single steps, a crossing, a re-bracketing) is proved on the cells it touches for every tape beyond them, stated once in a `Library` shared by a file's rules, and the pieces are chained by unification; only the start and end configurations are written out (36 reset rules of 1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA: 0.7 MB and 22 s, against 21 MB with `prove`) | new |
| `py/bbtools/machine.py` | parser of the standard format and the reference simulator | the many per-machine simulators |
| `py/bbtools/explore.py` | records, end-of-tape events and block lists of a run, for finding macro structure | new |
| `py/bbtools/invariants.py` | exhaustive search for conserved a·ones + b·pos + W[state] (mod m) | the holdout's mod-3 invariant, found by hand there |
| `py/bbtools/ctl.py` | finds the closed tape language from windows of K cells (`search`), runs the same closure test as Lean (`check`), lists the halts it allows, and writes it as a Lean file (`lean_file`) | new |
| `py/satctl.py`, `py/satctl_lean.py` | searches by SAT (python-sat) for a closed tape language given by two automata of n states (DFA or NFA on each side) that excludes every halt, checks a solution independently, and writes it as a Lean proof of non-halting (`TM.CTL.not_halts`); results on the open holdouts in `holdouts/satctl.json` | new |
| `c/tm.h`, `c/tmrun.c` | fast direct simulator (records, events, snapshots) | `bb6-holdout/stepper`, `blankrun` |
| `py/bbtools/explore.py` `tokens`, `turns` | the tape read as words (`a=10,b=110`, longest first, run-length coded) at the moments the head extends the tape, and the head's turns | new (for `bb6-1RB1RF_1LC0LB`) |
| `c/tokrun.c` | the same word view in C, for billions of steps | new |
| `py/bbtools/macro.py` | a macro-machine simulator: blocks of k cells, run-length coded, runs of a block crossed at once when the head comes out the far side in the same state; exact (tested cell for cell), and for machines whose sweeps cross long runs it takes about one macro step per run (10¹² steps of 1RB1RF_1LC0LB in 23 s) | new (for `bb6-1RB1RF_1LC0LB`) |
| `py/bbtools/cycles.py` | a linear cycle accelerator for the macro simulator: at sample points (default: the head at an end of the tape) it detects counts moving by constant increments, proves the one-cycle rule with `symtm` (changing and long counts as variables; a Lean theorem per rule), and applies k cycles at once with the exact step count k·S + D·k(k−1)/2, stopping while every shrinking count is still `margin` above what the rule needs; checked jump by jump against plain macro runs (the 1.42·10¹³ regime of 1RB1RF_1LC0LB: 126,612 cycles, 7.5·10¹¹ steps, in 0.6 s) | new |
| `py/bbtools/cjump.py`, `c/cjrun.c` | an exact accelerator for **two binary counters at a hub** (shift-overflow machines): learns the hub turn, the digit words and widths of each counter (a separate lowest digit, repeated separator words that borrows and carries cross) and an exact cost per event (constant + per changed digit + per separator crossed) from observed events, accepts the model only if it predicts every event (whole tape and step count), then jumps k events at once (stopping before a borrow could reach the top parsed digit), checks the next event directly and relearns on any mismatch; after an overflow it tries the four busiest turns as hubs and keeps the model with the most room, and a model of period p is only applied in the phase it was learned in; direct stepping in C through ctypes (built on first use); 1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA--- to 5.0·10^15 steps in 30 minutes | new |
| `py/bbtools/hubrules.py` | Lean rules for a `cjump.py` model: samples hub events, proves with `symtm` one rule per group of touched cells with the borrow length k a variable, and generalises pairs of literal rules that differ by one inserted word to a carry through j copies | new |
| `py/bbtools/rleaccel_rec.py` | `rleaccel.py` with recursive cycle rules, after the proof system of Shawn Ligocki's Quick_Sim: past shapes are kept across jumps, and the symbolic replay of a cycle may apply an earlier proved rule to symbolic lengths (jump count linear in a length, step counts exact polynomials summed with Faulhaber's formulas), so a counter inside a counter is jumped whole; tested against direct runs (`tests/test_rleaccel_rec.py`; 372 comparisons on 59 holdouts up to 3·10⁹ steps, no mismatch). Machines that stalled near 10¹⁷ with `rleaccel` reach 10²²⁰⁰⁰ to 10⁸²⁰⁰⁰ in five minutes. `K` with a trailing `b` (e.g. `2b`) runs on Quick_Sim's **back-symbol macro machine** (`rleaccel.BackMacro`: the head carries the block behind it, so a sweep that turns inside a block no longer breaks runs; 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA goes from 10¹¹ to 10²⁰⁰⁰⁰ steps in 30 s at K = 2), and `K = auto` first runs K = 1..6 with and without it for a quarter of the time and continues the run that got furthest. **Residue splits**: when a proof meets an inner rule that eats a run m > 1 cells per cycle (halving, thirding), the proof is redone with that length written as m·w + r, giving rules that carry the condition x ≡ r (mod m) **Affine (multiplying) rules** such as x → 4x + 15, as in Quick_Sim: a cycle may end with each length a nonnegative integer linear combination of the lengths; k cycles are one integer matrix power over monomials, so step counts stay exact (`--affine=exp` default keeps only exponentially growing ones, `all`, `off`; see `holdouts/recent-proofs/followup/affine-rules.md`) | new |
| `c/rleaccel.cpp` | the C++ port of `rleaccel.py` (same policy, macro counts agree run for run; 64-bit counts, so it stops with OVERFLOW near 10³⁷ steps, on the exact state before the jump that would pass the limit), 20 to 30 times faster than `rleaccel.py` per macro step. `K` with a trailing `b` runs on the back-symbol macro machine (`rleaccel.BackMacro`), `K = auto` probes K = 1..6 with and without it (`--probe` seconds each) and continues the furthest run, `--seconds` bounds a run. Tested (`tests/test_rleaccel_cpp.py`) against the Python program, cell for cell against `tmrun` (275 comparisons, K = 1..6, with and without the back symbol), and on BB(5) (47,176,870 steps at every K) | port of `rleaccel.py` |
| `py/bbtools/rleaccel_reprobe.py` | Drives `rleaccel_rec.py` and re-probes when the run stalls: the tape is converted to other block sizes (1..12), with and without the back symbol, the conversions race briefly, and the furthest goes on. Each conversion is checked cell for cell against the old tape without expanding it (Fine–Wilf); step counts stay exact. `--replay SCHEDULE --macro N` reruns a printed schedule. Tested against direct runs (`tests/test_rleaccel_reprobe.py`); see `holdouts/recent-proofs/followup/reprobe.md` | new |
| `driven-end/` | finds the split of busycoq PR #110 (a counter that only sends calls, each returning in a fixed state, into a messy end) in any machine, runs the end on its own (checked exactly against the whole machine on the PR #110 machine), a closed-language search for the end alone, and a survey of the undecided holdouts ([`driven-end/README.md`](driven-end/README.md)) | new |
| `c/ngramcps.c`, `py/bbtools/ngramcps.py` | the n-gram Closed Position Set decider of the Coq-BB5 paper (arXiv 2509.12337, Algorithm 2) with separate left and right widths and the fixed-length and LRU history augmentations, a worklist version of the paper's loop; on a halt it writes the derivation, marked real or unreal against a direct run. The Python file is the pseudo-code transcribed, the reference the C program is tested against | new (for `bb6-holdout/ngramcps`) |
| `c/ngramtwin.c` | a certificate that NGramCPS at a width must fail: a configuration that halts, all of whose windows of that width occur in the run from blank tape where the decider records them | new (for `bb6-holdout/ngramcps`) |
| `c/parts.h`, `c/run_parts.sh`, `py/merge_parts.py` | a search split into parts: output protocol, resumable parallel runner, checked merge (refuses missing or unfinished parts) | `bb6-holdout/dfs/run_parts.sh`, `merge.py` |
| `c/windowscan.c` | an example part program: every K-cell word in a state, run T steps | new |
| `c/pdfar.cpp` | a one-sided finite automata reduction with the other side exact: the left side is a window DFA, the right side a pushdown stack, and the reachable set is computed exactly by post* saturation; never halts if no reachable state can fire a halting transition. Claims none of the 53 holdouts proved halting; decides none of the 608 holdouts for K up to 10 on either side | new (for `holdouts/1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC`) |
| `c/rlepds.cpp`, `py/rlepds_replay.py`, `py/roundchc.py` (and `py/lemcert/run_tail.py`, which uses its tail summaries) | procedure summaries with one side of the tape exact (a pushdown stack) and the other side abstracted to its nearest runs and repeated patterns with capped counts, then BLANK or ANY: the certificate shape of cryptids PR 37, computed by fixpoint. The replay script shows where an abstract path to a halt lost a fact. Claims none of the 35 proved halters; proves none of the 64 proved non-halters and none of the 509 open holdouts. `enter=Qh` gives tail-excursion summaries for every tape. `roundchc.py` (experimental) writes a machine as Horn clauses over tape shapes using those summaries; Spacer runs out of memory on it (`holdouts/recent-proofs/followup/rlepds-nov26.md`) | new |
| `patcount/` | technique C of the second brainstorm: the counter program of a machine made from n-cell pattern counts on each side of an exact window, explored with capped counts (`patcount.cpp`), and a rearrangement test that says whether any invariant in a pattern-count vocabulary can exist for a machine (`shuffle_test.py`). Decides nothing; see `holdouts/recent-proofs/followup/pattern-counts.md` | new |
| `pages/build_status.py` | a proof-status page from JSON, every claim tagged kernel / native / trusted / heuristic / open | the design of `pages/proof-status.html` |
| `pages/explainer_status.py` | writes the status panel of an explainer page (a JSON block) from a machine's `status.json`; `check` tells a test whether the page is current | `bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/explainer_status.py` (which keeps its copy) |
| `pages/build_explainer.py` | an interactive explainer page from the same JSON for any machine: the table, where it can halt (generated from the table), the machine running in the browser, a space-time diagram, the records, the ledger; hand-written sections go in the JSON | the explainers of the other machines, whose common parts it generalizes |
| `c/triage.c`, `py/bbtools/triage.py` | a first look at many machines: a run of 10^9 steps with the reach of each side at every power of two of steps, the record times and late tapes, as one JSON line; the Python side fits a growth exponent to each side and names its shape (exp, sqrt, power, linear, fixed) | new (for `holdouts/`) |
| `c/cfgmatch.c`, `c/lockstep.c`, `c/tapehash.c` | relations between machines, by running them: configurations common to two runs (up to a shift, a mirror, a renaming of states, or whatever the states), two runs compared step by step, and hashes of a run for finding candidates among many machines | new (for `holdouts/related.py`) |
| `lean/TM/Sync.lean`, `py/syncpair.py` | a re-sync bisimulation of two machines over a closed tape language of the first one's run: from every configuration where the runs are together, both halt or they agree again after n ≥ 1 and m ≥ 1 steps; certificate trees checked by `decide` (`TM.Sync.checkAll`), soundness `TM.Sync.halts_iff` (one halts from blank tape iff the other does); the Python side finds the certificate (windows, or SAT DFAs in a loop that forbids failing contexts), writes the Lean file, and runs two machines together counting their breaks | new (for `holdouts/EQUIVALENCES.md`) |
| `c/cfghash.c` | sampled hashes of a run's tapes relative to the head, forward and mirrored, chosen by the tape alone, for finding runs that meet later among many machines | new (for `holdouts/EQUIVALENCES.md`) |
| `c/slicememo.cpp`, `c/tapeat.c` | a memoized engine for runs far past direct simulation, in the style of DeepMind's F08 halts: the tape is a stack of fixed-width slices on each side of a window, a memo maps (side, slice, state) to how the head leaves it, and one repeating run per side (the crystal wall) is kept with abstract counts and affine maps; with `-DEXACT` it gives the exact step count. It reproduces the halt of `1RB0RD_1RC0LF_0LA0RB_1RE---_1LB1RA_0LE0LF` at 8,858,384,066,696,346,875,382,727,786 steps in about two seconds; `STOPAT` prints the tape at a step for comparison with `tapeat` (`tests/test_slicememo.py`) | new |
| `py/bbtools/recaccel.py` | a cycle accelerator like `rleaccel.py` whose symbolic replays may use earlier rules (a translation rule applied a symbolic number of times), with affine rule outputs and step counts as exact polynomials; also the expression classes (`Lin`, `Poly`, Faulhaber sums) used by `regaccel.py`. Stalls on odometer tapes, which have no repeating cycle | new (halt hunt, 18 Nov 2026) |
| `py/bbtools/regaccel.py` | a region-memo accelerator for counters at the left end of the tape (odometers, nested countdowns): for each stretch of tape from the left end, the run until the head first leaves it is computed by a symbolic run (long runs as variables, the assumed linear inequalities recorded) and reused for every tape of the same pattern; inside a stretch, a pattern that comes back with every count moved by a constant is proved for all counts and jumped. Exact, step count included; a mirrored table puts a right-end counter on the left (`mirror`) | new (halt hunt, 18 Nov 2026) |
| `py/regcheck.py`, `c/snap.c` | checks `regaccel.py` cell for cell: every configuration of the accelerated run with blank tape right of the head, up to a step bound, against a direct run | new |
| `tests/test_tools.py` | tests of all of the above (C against Python, known champions, symbolic against concrete, generated Lean compiled) | new |
| `segreplay/` | segmented replay of a visit map: from a list of cases (or a Lean `Phases.lean`) it writes the Coq checker on machine integers, its generated correctness proof, a C runner and the Coq segments; also a perturbation probe that estimates expected halts per doubling of a run (see `segreplay/README.md`) | new (generalises the busycoq proof of 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC) |

The other machine's C exhaustive search itself (`bb6-holdout/csearch/nrefdfs2*.c`) runs that machine's mark model and
is not generic; what carries over is its harness: split into parts, run them in parallel, merge and check.

## Adding a machine

`bb6-1RB0LF_1RC0LB/` is the smallest complete example (with a generated explainer); `bb6-1RB1RF_1LC0LB/` has a hand-written one. For a new machine `M`:

1. `python3 -m bbtools.leangen M Namespace` (from `tools/py`) writes `lean/Machine.lean`; add `lean/Blank.lean` with
   `blank_runs` goals and a `lean/check.sh` that calls `tools/lean/check.sh . Machine.lean Blank.lean ...`.
2. Put the machine's own scripts in `py/` (import `bbtools` from `../../tools/py`) and tests in `tests/` that compare
   the generated files and the page with what the tools write now.
3. Write `status.json` and build `pages/<short name>/proof-status.html` with `pages/build_status.py` and
   `pages/<short name>/explainer.html` with `pages/build_explainer.py`; link them from `pages/index.html`.
4. Add the machine's Lean check and tests to `.github/workflows/tests.yml`.

## Use

```sh
bash scripts/setup-lean.sh && . /etc/profile.d/lean.sh      # Lean 4.34.0, core only
tools/lean/check.sh                                         # library and its tests
python3 tools/tests/test_tools.py                           # everything, Lean included when installed

cd tools/py
python3 -m bbtools.leangen MACHINE Namespace > Machine.lean
python3 -m bbtools.invariants MACHINE
python3 -m bbtools.ctl MACHINE 3                              # where can it halt?  then: ... 3 lean Namespace > F.lean
python3 tools/py/satctl.py MACHINE 8 8 dd > out; tail -1 out > c.json   # SAT search (pip install python-sat)
python3 tools/py/satctl_lean.py MACHINE Namespace c.json > SatCTL.lean  # if SAT: the Lean proof
python3 -m bbtools.explore records MACHINE 100000
python3 -m bbtools.explore tokens MACHINE 3000000 a=10,b=110 L 40     # the tape as words at the left end
python3 -m bbtools.explore turns MACHINE 1681 2200                    # every turn of the head
python3 -m bbtools.macro MACHINE 4 1e12                                # macro machine, blocks of 4 cells
python3 -m bbtools.cycles MACHINE 4 2e13                               # the same with proved cycle jumps
python3 bbtools/cjump.py MACHINE 1e3000 600                           # two counters at a hub: exact jumps, 600 s
python3 bbtools/rleaccel_rec.py MACHINE 2 300                         # run-length blocks, recursive rules, 300 s
python3 bbtools/rleaccel_rec.py MACHINE auto 300                      # the same, block size and back symbol chosen by a probe
python3 bbtools/rleaccel_reprobe.py MACHINE 300                       # the same, re-probed whenever the run stalls
python3 -c 'from bbtools.symtm import prove; print(prove("MACHINE", "rule", "L A> 1^n R", "L 1^n A> R")[0])'

gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun MACHINE 1000000000 at F L
g++ -O2 -o rleaccel tools/c/rleaccel.cpp && ./rleaccel MACHINE auto 1e12 --seconds 300   # C++ run-length blocks, probe
gcc -O2 -o tokrun tools/c/tokrun.c && ./tokrun MACHINE 10000000000 a=10,b=110 L 1000
tools/c/run_parts.sh 64 4 out ./windowscan MACHINE A 24 1000 && python3 tools/py/merge_parts.py out/part_*.txt
```

Conventions: step counts are bbchallenge's (the halting transition counts); `steps n c = some c'` in Lean is n
ordinary transitions. A trust level is part of every result: Lean kernel, `native_decide`, trusted computation,
heuristic.
