# 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE

bbchallenge id 124869. One of the six-state holdouts whose halting from blank tape is open (group G11, family **blocks of 4m+2 ones, irregular digits**). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LA |
| B | 1RC | 1RA |
| C | 1RD | 1RE |
| D | 1LC | --- |
| E | 0RB | 1LF |
| F | 1RA | 0LE |

## Status

Open. Lean: the halting configurations and bounded runs (`lean/Blank.lean`); the halting context `C> 0 1`, four contexts that lead to it and 7 shift rules (`lean/Rules.lean`, kernel); the converse, every configuration that halts 1, 2 or 3 steps later (`lean/HaltPred.lean`, kernel). C: no halt in 20,000,000,000 steps; the gap-parity law (below) holds in 3·10^9 steps.

## What it does

The head sweeps back and forth and rewrites the tape on every pass. Moving left, E and F alternate on a block of
1s (E keeps a 1, F writes a 0), so `1 1 1 1 1` becomes `1 0 1 0 1`; A, entered from F on a 0, erases a run of 1s.
Moving right, A writes a 1 on each 0 and B steps over each 1, so an alternation becomes a solid block again; at a
run of 0s, A, B, C and D fill up to four cells and D turns back. Between sweeps the tape left of the head is a list
of blocks `0 1^a` with a even (mostly 2 mod 4, sometimes 0 mod 4) and the tape right of it a list of alternations
`1 (0 1)^k` separated by gaps `0^(4j+2)`; the two ends of the tape are irregular (`c/at.c` samples it).

Halting: the halting transition is D reading a 1, reached only from `C> 0 1` (both directions in Lean: `halt_ctx`, `halt_iff_1`). Going back further (Lean,
`lean/Rules.lean`): moving right, B on `0 0 1` or A on `0 0 0 1` halts, and so do `0 B> 1 1 1` and `0 F> 0 1 1`
(A erases the two 1s and turns onto `0 0 1` in B). The only other configuration two steps before a halt is `0 D> 0`
(`halt_pred_2`), which cannot occur since D is entered only from C writing a 1 and moving right (from the table, not
in Lean).

**The gap-parity law.** Each time the head moves right from a 1 onto a 0 (`c/gaps.c`, 3·10^9 steps): A finds a
single 0 (290,346,873 times) or a run of even length (2 mod 4: 96,765,873; 0 mod 4: 1,283), never an odd run; B
finds a single 0 (48,384,348) or an odd run (1 mod 4: 96,764,414; 3 mod 4: 1,632), never an even one. The halt needs
exactly the missing cases (a run of 3 before A, of 2 before B). So the machine halts if and only if, eventually, a
right sweep reaches a gap with the wrong parity for its arrival state. Why the parity holds is not proved: A and B
alternate cell by cell on an alternation, a trip with A arriving fills 4 cells of a gap and one with B arriving 3,
and the left sweeps leave gaps of length 2 mod 4, but the bookkeeping through the irregular ends was not done.

Automata tried (none closes):
- `c/far.c` (finite automata reduction: a DFA of n states on the left part, the least co-closed NFA on
  (state × DFA state) + bottom for the rest): no certificate with n ≤ 7, DFA on the left or on the right (23,836,540 DFAs each way at n = 7).
- A closed-tape-language search whose automata on each side are a hand-written grammar (blocks `1^(4m+2)` on the left,
  alternations and gaps `0^(4j+2)` on the right, lengths mod 4) times a window of 2–8 cells, started from blank tape
  or from the configuration at step 1,000,002: the abstract run escapes the grammar at the two ends of the tape
  (the left blocks of length 0 mod 4, the right end's lone 1 and free gap) and reaches a halt.

## Files

- `lean/HaltPred.lean` (every configuration that halts after exactly k more steps, k = 1, 2, 3, both directions) is written by
  the batch's generator: `python3 ../1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/py/halt_pred.py 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE 1 2 3 > lean/HaltPred.lean`.
- `lean/rules.py` writes `lean/Rules.lean` (the halting contexts and the shift rules, proved by `bbtools.symtm`):
  `cd lean && python3 rules.py > Rules.lean`.
- `c/gaps.c`: the gap-parity counts, `./gaps M 3000000000` (about 30 s).
- `c/at.c`: the tape each time the head is in a state on a symbol, `./at M 300000000 E 0 1000`.
- `c/grammar.c`: the refined side grammars checked on the run, `./grammar 1000000000` (about 5 s).
- `py/token_machine.py`: token parse and one-step replay of the run (section "The token machine").
- `py/parity_ctl.py`: the closed-language explorer of "The parity law", `python3 py/parity_ctl.py WL WR`.
- `c/far.c`: the finite-automata-reduction search, `./far M 7` and `./far M 7 m` (shared by the batch).
- The near-miss counts come from `c/ctxcount.c` and `c/forbid.c` in
  [`../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c`](../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c).

## The parity law (7 December)

**It is a statement about the tape.** In a right sweep A always reads a cell after B read a 1, and B a cell after A
read a 0, so A stands on the first cell of a run of 0s and B on the second. "A finds 1 or an even run, B finds 1 or
an odd run" says: every run of 0s right of the head that a sweep enters has length 1 or even. (B entering a run after
`E0 -> 0RB` is not counted and needs nothing: E's 0 is the first cell of the gap.)

**Why it holds, by hand** (s = the last separator left of the head):
- a sweep started by E at s keeps A on cells of the parity of s (the open left run is odd in A, even in B); one
  started by F erases at once;
- A at an even gap G >= 4 fills four cells and D turns, leaving G - 4; a gap of 2 is filled by A and B, C reads the
  next 1 and E writes a new separator without turning;
- the left sweep over the block s+1..t ends at E when the block is even (then `11 0` and a new sweep) and at F when it
  is odd: F writes 1 on s, A erases back over the previous block b to its separator, writes 1 there, B, C, D fill three
  cells and D turns; **the gap left behind has exactly b cells**, so even blocks give even gaps;
- A on the second 1 of a defect `11` erases back to s and leaves p - s - 2 cells, even because A is on the parity of s.

What is missing is the global part: that these local cases are the only ones that occur. The run keeps more structure
than parity (`c/grammar.c`, 10^9 steps, no exception beyond the head cell): 1-runs right of the head have length 1 or
2, a defect `11` has a single 0 on each side and two defects in a stretch without `00` are an odd distance >= 5
apart; a gap of length 0 mod 4 is never followed by `1 0 1 1`; blocks and gaps are 2 mod 4 except a few irregular
ones (0 mod 4), mostly near the two ends. Defects come from gaps of length 0 mod 4, whose last four cells are filled
exactly.

**Closed languages tried, none closes** (`py/parity_ctl.py`, the abstraction of `TM/CTL.lean` with automata given
as inward DFAs, escapes counted as failures): the parity grammar of each side times an exact window of 0 to 8 cells
(window cells exempt or checked); the refined grammar above with only the head cell relaxed, windows up to 7 cells;
run-length windows of 1 to 4 runs; run-token k-gram languages learned from the run (k = 2, 3; lengths exact below 3
to 7 and mod 4 above; the grams of 10^9 steps are those of 10^8, so the failures are not rare real patterns). Each
abstract run forgets something it needs (that a gap was exactly 4, or that the far side is the tape end), rebuilds
`gap 4, 1 0 11`, fills it to `11 0 11` and reaches an odd gap.

## The token machine (8 December)

Stop the run at two kinds of points: **D** (state D reading 0) and **S** (C reading 1 right after a right move). At
every such point of the run the tape parses as closed blocks of 1s with single-0 separators, an open block of c ones,
the head, a gap of g zeros (at D), then *chains* `(k, z)`: k ones at step 2 followed by z zeros (z = 0 is a `11`
defect). `py/token_machine.py` parses the tape and replays one step from the tokens alone; it reproduces the run, and
each step changes at most two tokens per side:

- D, c odd: push chain ((c+1)/2, g-1), go to S with c = 1;
- D, c even: erase the two nearest blocks b2, b3, push (c/2, g-1), go to D with c = b3+3, g = b2+1;
- S at (k, z): close block c+1; then z >= 4: D with c = 2k, g = z-3; z = 2: S with c = 2k-1; **z = 3: halt**;
- S at a defect (k, 0) then (k2, z2): D with c+4, g = 2k-3, next chain (k2-1, z2) (gaps merge when k2 = 1).

So c at S is always odd, closed blocks are always even, and pushed gaps are even. The only events that can break the law
are a defect followed by a lone 1 (the gaps merge into an even g), a defect with k = 1, and the left end. In the run the
right side is a generic interior (k odd >= 3, z = 2 mod 4) followed by a short irregular tail at the blank end, where
the last gap counts down by 4 per visit. Token n-gram closures (2 to 4 tokens) and token-level CTLs with irregular-token
counters do not close. They lose the distance to the tape end, or the life cycle of a 0-mod-4 block.

## Next steps

Follow each irregular token (0-mod-4 gap, `11` defect, even chain, 0-mod-4 block) from birth in the right-end tail to its
death, write that life cycle as a finite table, turn it into the token invariant, and prove the five rules in Lean with
`bbtools.symtm` (lengths as variables). Thread notes with all tools: project folder `parity-law/` (NOTES sections 10-14).

## Pages

- [`pages/holdouts/1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/explainer.html`](../../pages/holdouts/1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/explainer.html)
- [`pages/holdouts/1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/proof-status.html`](../../pages/holdouts/1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE 20000000000
gcc -O2 -o ctxcount holdouts/1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c/ctxcount.c && ./ctxcount 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE 1e9 C 2
```
