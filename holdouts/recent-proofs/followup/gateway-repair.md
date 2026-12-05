# Gateway certificate repair (lead 13, 5 December 2026)

Lead 13 of the 5 December list: for the **118 open machines with exactly one gateway transition** (`gateway_transitions`
in [`mutation-map.json`](mutation-map.json)), take the n-gram CPS or FAR certificate that settles a variant with that
transition changed, add the contexts in which the original fires the transition, and test whether the result stays
closed. Per-machine table: [`gateway-repair-sweep.tsv`](gateway-repair-sweep.tsv).

**Result: no machine closes.** Nothing is decided. The literal repair cannot work, and three sound refinements aimed at
the gateway (12,980 runs) close none of the 118.

## 1. The literal repair is impossible

N-gram CPS (plain, fixed history, LRU) and mxdys's CPS_LRU and RWL_mod each compute the **least** set of abstract
configurations that contains the blank start and is closed under the machine's steps, for fixed settings. Any closed set
at the same settings contains that least set. The original's least set reaches the halt (that is why it is a holdout), so
no set built from the variant's certificate plus the original's gateway contexts can be closed at the same settings.
Repairing the certificate therefore needs a finer abstraction, not a bigger set.

Checked directly: each original was run at every setting that settles one of its gateway variants (185 machine and
setting pairs: 129 n-gram, 56 FAR). None closes: 128 n-gram runs reach the halt, 1 hits the budget, 56 FAR runs fail.
`tools/py/gwrepair/orig_check.py`.

## 2. Gateway-aware refinements

`tools/c/ngramgw.c` is `ngramcps.c` with the named transition `t` tracked. All three are sound: each is the same machine
with a larger state set or tape alphabet, the extra data a function of the run so far.

| option | what it tracks | idea |
|---|---|---|
| `-P K` | how many times `t` has fired, capped at `K`, carried in the state | separate the world before the first gateway event (the variant's world) from after it |
| `-K K` | per cell, how many times `t` fired there, capped at `K` | tell the gateway's own cells apart |
| `-S` (with `-P`) | each cell stamped with the phase it was written in | stop n-grams written after the event from feeding configurations from before it |

Sweep (`tools/py/gwrepair/sweep.py`, budget 4·10⁶ configurations and 120 s per run):

- `-P` 1, 2, 4; `-K` 1, 2, 4; `-P 2 -K 2`; `-P 8 -K 4`; at windows 2 to 6, `-H 1` at 2 and 3, LRU at 2 to 4:
  9,440 runs, 8,937 reach the halt, 503 hit the budget, **0 close**.
- `-S` with `-P` 1, 2, 4, 8 (and `-P 2 -S -H 1`) at windows 2 to 5 and LRU at 2 and 3: 3,540 runs, 3,446 reach the halt,
  92 hit the budget, 2 overflow the symbol table, **0 close**.

## 3. Where the abstract halt comes from

For the 96 machines whose variants an n-gram setting settles, the halting derivation of the original at that setting with
`-P 4`, checked against 2·10⁶ real steps (`tools/py/gwrepair/diag.py`):

| derivation | machines | meaning |
|---|---:|---|
| reaches the halt without firing `t` at all | 13 | the halt in the abstraction comes from n-grams written after a gateway event, used before one: the gateway "pollutes" the n-gram pool. `-S` was built for these; it does not help |
| leaves the real run before the first gateway event | 28 | the abstraction fires `t` in contexts the run does not show (the variant's certificate does not pin the gateway's context) |
| leaves the real run only after a gateway event | 53 | the event itself is fine; what follows it is over-approximated |
| budget | 2 | |

The other 22 machines have only FAR-settled variants (no n-gram derivation to read).

## 4. Reading

The mutation map's gateway list is a list of where a proof has to work, as it said. It is not a short cut: the rare
event is where these machines' behaviour changes regime (51 of the 118 fire the gateway at most 100 times in 10⁸ steps),
and a closed set has to describe the machine on both sides of it. Small-window abstractions, with or without the
refinements here, cannot. A proof for any of these machines needs a description of the long-range state at the gateway
(a counter or word invariant), which is machine-specific work.

Scratch data (sweep JSON, derivations): `/mnt/project-files/gateway-repair/`.
