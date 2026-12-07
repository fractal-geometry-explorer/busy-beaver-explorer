# rcs: rule-level closed sets

A generic closure search whose steps are **symbolic runs** of `bbtools.symtm` (single steps and the shift rules
`TM.cross_r` / `TM.cross_l` that the Lean rule files are proved with), taken from one checkpoint to the next, over
tapes written as **runs of chosen words with abstract counts**. Leads-50 of 7 December 2026, item 35. It makes
`holdouts/1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB/py/closure.py` (words 10, 11, 00, one machine) generic.

## The abstraction

An abstract configuration is `(L, q, R)`: the items of the tape in a window of `RAD` items on each side of the head,
in tape order, with `$` where a side reaches the blank end. An item is

- a literal, at most `LITMAX` cells (`0110`),
- a run `(w)^c` of a word `w` of the word list with an exact count `RUNMIN <= c < T`,
- a run `(w)^m+` with `m + P·v` copies for some `v >= 0` (at least m, and m mod P).

Beyond the window the tape is any word whose `N`-grams of items are in the recorded gram sets (NGramCPS). A step runs
the window symbolically (large counts as variables `m + P·v`; whole runs crossed at once by shift rules) until the
next checkpoint (`CHECK=E` or `CHECK=E0,A1`: a state, optionally with the symbol read; empty: every step). A count
that may be 0 is split (`m` exact, or `m+P` and more). Touching the far tape extends the window by every gram that
fits. The result is re-read into items: literals are scanned for runs of the words, counts are widened (exact below
`T`, else `T + (c − T) mod P`), long literals are cut, and items pushed out of the window become grams. The set is
closed when nothing new appears. With no halt in it, the machine never halts from blank tape.

Two rules keep this sound, both found by the soundness test: an item next to the far tape is never rewritten in place
(its gram links the window to the far tape; the window is extended first), and a split or a word re-bracketing that
needs a count to be positive splits the input count instead of guessing.

## Usage

```sh
python3 tools/py/rcs/rcs.py MACHINE words=1,0,10 P=2 T=6 RUNMIN=2 LITMAX=2 N=4 RAD=5 CHECK=A SEED=2e5 MAXPROC=1e6 [OUT=set.json] [ALLFAIL=1]
python3 tools/py/rcs/rcs.py check set.json      # independent re-check of a saved closed set
python3 tools/py/rcs/soundness.py FILE           # halting machines (one per line) must never close
python3 tools/py/rcs/soundness.py 5 40 100 1e5 1 # or: random 5-state machines halting in [100, 1e5] steps
```

`SEED=S` adds the windows and grams of the real run's first S steps (at the checkpoints) before the search, which
saves the search from rediscovering them; it is sound either way, since everything is then closed under steps.
On a failure the script prints the abstract path from the start to the halt (or to the configuration it could not
step), which shows where the abstraction let a fake tape in.

How to choose the parameters for a machine with Lean rules: `words` = the words its rules repeat (`(01)^n`,
`(110)^n`, `1^n`), `CHECK` = the state the rules start and end in, `P` = the modulus its lemma is about (2 for a
parity law, 3 for runs mod 3), `T` small (3 to 6; every exact value below `T` multiplies the set).

## Tests (7 December 2026)

- Soundness: 112 random 5- and 6-state machines that halt after 40 to 10^5 steps, 6 settings each (with and without
  checkpoints, words 1/0, 10, 110, 01, moduli 2 to 4): no false closure. The test caught one real bug on the way (a
  split of a count next to the far tape dropped configurations, so a 179-step halter closed); fixed before any run
  below.
- 150 of 150 random 5-state machines that do not halt in 20,000 steps close with one of two small settings;
  saved sets pass `check`.
- Not yet: a Lean or Coq certificate from a closed set (the steps are symtm runs, which `symtm.prove` can already
  turn into Lean theorems; the gram bookkeeping would need a CTL-style checker in Lean).

## Results on the board machines

See [`holdouts/recent-proofs/followup/rule-level-closed-sets.md`](../../../holdouts/recent-proofs/followup/rule-level-closed-sets.md).
None of the nine machines of items 5, 6, 11, 12 and 16 closes yet.
