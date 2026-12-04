# Weighted closed tape languages (WFAR-style decider)

Item 3 of `/mnt/project-files/notes/next-30-20261204.md`: run a weighted finite automata reduction on every open
holdout. The upstream code (Iijil's MITMWFAR in Go, Coq-BB5's `Verifier_WFAR`) is outside what this project can
read, so this is an independent formulation of the same idea, with its own checker. **Result: no open holdout
closes, and none of the 127 benchmark machines closes either** (details below).

## The closed set

Two weighted DFAs over {0,1}, one per side. The left one reads the cells left of the head from the far (blank) end
toward the head, the right one reads the cells right of the head from its far end toward the head. Every
transition carries an integer weight, and the blank self-loop of the start state has weight 0, so the padding
does not matter. For a configuration let `qL, X` be the left automaton's state and summed weight and `qR, Y` the
right one's. The certificate gives, for each abstract state `t = (qL, machine state, head symbol, qR)`, an
octagon `V(t)`: bounds on `X`, `Y`, `X+Y` and `X-Y`. The set is

    C = { configurations : (X, Y) in V(qL, s, b, qR) }.

A step that moves right appends the written symbol to the left word (`qL, X` follow the automaton) and pops the
head-side cell `c` of the right word: the new right state is any `p` with `delta_R(p, c) = (qR, w)`, and
`Y' = Y - w`. Two facts sharpen this: `X` lies in `rng(qL)` and `Y` in `rng(qR)`, the minimum and maximum weight of
any word that reaches that state (computed once per automaton, unbounded when a cycle of non-zero weight is
reachable). This is where weights add power over FAR: a state whose words all carry weight >= 1 cannot be entered
when the counter is 0, so a count reaching zero is seen exactly.

`C` contains the blank start (`V(0,A,0,0)` holds (0,0)), is closed under a step, and gives no abstract state with
an undefined transition a value. So a closed certificate proves the machine never halts.

## Files

| file | what it is |
|---|---|
| `wfar.cpp` | search: enumerates canonical weighted DFAs per side (n states, weights in [-W, W], at most `MAXNZ` non-zero weights; the left automaton's first non-zero weight is positive, since negating both sides gives the same set), runs the octagon fixpoint with widening for every pair, writes a `.wcert` when one closes |
| `wcheck.py` | independent checker of a `.wcert`: recomputes the weight ranges, checks start, halting and one-step closure with its own integer inference (sums of two constraints, halved with rounding); `--sim N` also runs the machine N steps and checks that every configuration visited lies in `C` |
| `bench.sh` | one machine through the configurations below, prints `NONHALT` only after `wcheck.py --sim 100000` accepts; the format `holdouts/benchmark/run.py` reads |
| `driver.py` | the same for a shard of a machine list as a `longrun` job |
| `rgen.c` | random six-state machines that run T steps without halting over a wide tape (controls) |

Configurations (left states, right states, weight bound, non-zero weights): (1,1,3,any), (2,2,2,any), (1,3,1,2),
(3,1,1,2), (2,3,1,2), (3,2,1,2); "full" adds (3,3,1,2), (2,4,1,2), (4,2,1,2), about 2.5 minutes per machine.

```
g++ -O2 -std=c++17 -o wfar wfar.cpp
MAXNZ=2 ./wfar list.txt 3 3 1 4 20000 0 certs/   # nL nR W widen-after maxwork mode(0 weighted, 1 all weights 0)
python3 wcheck.py --sim 100000 certs/*.wcert
```

## Results (4 December 2026)

| run | closed | wrong |
|---|---|---|
| 100 random halters (halt after 20 to 3,000 steps) | 0 | 0 |
| 100 random machines that run 3,000 steps: weighted (2,2) / same automata unweighted | 95 / 76 | 0 |
| 10 random non-halters that no pair of unweighted automata with up to 4+4 states closes | 4 (with 2+2 or 2+3 states) | 0 |
| benchmark, 127 decided holdouts, small configurations | 0 | 0 |
| benchmark, 74 decided non-halters of classes N1, N2, N4, N5, full configurations (longrun jobs `wfar-bench-nonhalt-s0..3`) | 0 | 0 |
| **499 undecided holdouts, small configurations** | **0** | |

Every certificate found passes `wcheck.py` and a 100,000-step simulation check (99 certificates).

The tool fails the benchmark gate, so the full configurations were not swept over the open machines (about 20 CPU
hours). That agrees with the wiki's remark that MITMWFAR is too weak for BB(6) holdouts, and with
`notes/tokfar-20261204.md`: the regular part of any invariant for these machines needs hundreds of states, and a
counter on top of a 2 to 4 state automaton does not replace it. A weighted variant could still pay off as a layer
over a large generated DFA (the FAR certificates of `tools/far/`), with the weights counting blocks of that DFA.
