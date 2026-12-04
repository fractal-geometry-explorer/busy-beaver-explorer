# Positive-control benchmark: the decided holdouts

`decided.json` lists 127 BB(6) holdouts whose halting is settled, each with its verdict and the kind of argument
that settled it. `run.py` runs any decider on them and scores it class by class.

**Rule for new sweeps.** Before a new technique is swept over the open machines, run it here first. It should
close at least one machine of the class it is meant for, and it must give no wrong verdict. Twice already
(token FAR, remainder shields) a sweep went over every open machine and only afterwards turned out to close none
of the known cases either. Ten minutes here would have shown that.

## What is in it

| Source | Machines |
|---|---|
| Holdouts on the 608 list with `decision` set in their `status.json` (92 of them later dropped from the 515 list as decided upstream) | 109 |
| Stack-reduced machines from `STACK_REDUCTION_TO_DECISION.md` that were decided before the 608 list (`on_608: false`) | 17 |
| `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC`, halting by our busycoq PR 120, not yet marked decided in its folder | 1 |

Fields per machine: `verdict`; `method` (below) with `method_conf` (`high` when it comes from the proof's own
description, `low` when inferred from the machine's summary) and `method_note`; `behaviour` (the community
tracker's class); `on_608`, `on_515`, `stack_reduced`; `proof` (where the proof is); `folder`; `summary`.

## Method classes

The letters follow `STACK_REDUCTION_TO_DECISION.md`, section 3.

| Class | The argument | Halts | Never halts |
|---|---|---|---|
| H1 | accelerated exact run to the halt (macro simulator, era skips, closed-form drains) | 42 | |
| H2 | level tower carried by residues (symbolic run lengths, residues mod 2^k or 3^k) | 3 | |
| H3 | longitudinal segment rules (Skelet-1 style moving wall) | 2 | |
| N1 | a cycle at some level: translated cycler, exact bouncer, reduced orbit repeating with shifted or scaled counts | | 15 |
| N2 | closed invariant on a block, stack or counter abstraction (pair-stacks, Bell eats counter, shift-overflow counters, closed sets of symbolic tapes) | | 49 |
| N3 | residue shield: a congruence rules out the halting branch | | 1 |
| N4 | regular or pushdown language on (re-tokenised) tapes: FAR, CTL, n-gram CPS, DFA transducers, pushdown automata, contracts | | 6 |
| N5 | special structure: fractal in bouncer, bouncer with fixed crystals | | 4 |
| E | decided only as a member of an equivalence class | 4 | 1 |

Several N2 proofs also use a residue argument (noted as "N2+N3" in `method_note`). A tool aimed at N3 should
expect to find its cases inside N2 too.

## Running a decider

```
python3 holdouts/benchmark/run.py --cmd 'COMMAND {tm}' [--timeout 60] [--jobs 4] [--method N2,N4] \
    [--verdict nonhalting] [--on608] [--target N4 --need 1] [--save out.json]
python3 holdouts/benchmark/run.py --selftest
```

`{tm}` becomes the machine and `{id}` its bbchallenge id. The decider's verdict is read from a line
`result X`, or else from the last line that says `HALT`/`HALTS`, `NONHALT`/`NONHALTING`/`INFINITE`, or
`UNKNOWN`/`LIMIT`. Timeouts and crashes count as no verdict. A verdict that contradicts the proof is `WRONG` and
makes the run exit with status 2. With `--target`, the run exits 0 only if it closed at least `--need` machines of
those classes with no wrong verdict.

The same files are in the shared project folder at `/mnt/project-files/benchmark/`, for threads that work
without a clone of the repository.

## Baselines

`baselines.md` records what the existing deciders close here. Add a line when you run a new tool.

## Rebuilding

`python3 holdouts/benchmark/build.py` rebuilds `decided.json` from the folders' `status.json`, `external.json`,
`STACK_REDUCTION_TO_DECISION.md` and `methods.json`. When a machine becomes decided, add its method to
`methods.json` (the build stops and names any decided machine that has no label) and rebuild.
