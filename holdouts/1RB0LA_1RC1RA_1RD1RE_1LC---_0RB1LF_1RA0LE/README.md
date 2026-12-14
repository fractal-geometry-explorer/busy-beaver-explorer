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

Open. Lean: the halting configurations and bounded runs (`lean/Blank.lean`); the halting context `C> 0 1`, four contexts that lead to it and 7 shift rules (`lean/Rules.lean`, kernel); the converse, every configuration that halts 1, 2 or 3 steps later (`lean/HaltPred.lean`, kernel). On the token machine (`lean/Tokens.lean`, kernel): the parity law can break only through one shape, a defect followed by a lone 1 and a finite gap; the irregular lengths move as conserved charges (section "The charge life cycle"), so the law is one race between charges and rare lone 1s. Scars planted at real defect events reach that shape about 1% of the time and then halt on the real machine, so the race is not won by structure (section "Planted scars"). C: no halt in 20,000,000,000 steps; the gap-parity law (below) holds in 3·10^9 steps.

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
- `py/charge_life.py`: the token rules as arithmetic (`check N`) and the charge tracker (`run N`), section "The charge life cycle".
- `py/charge_closure.py`: the closed set over charge skeletons, `python3 py/charge_closure.py 8 2 10 2000`.
- `lean/Tokens.lean`: the token machine, `good_step`, `good_no_halt` and the charge table (`ch_*`).
- `c/plant.c`: the token machine in C with scar planting, `./plant 1.3e11 2e8 dump.txt` (about 25 minutes); `py/plant_tapes.py dump.txt` turns the planted configurations that reached Danger into tapes and `c/tmfrom.c` runs them on the machine, `./tmfrom 20000000000 < tapes.txt` (section "Planted scars").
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

## The charge life cycle (9 December)

**The rules as arithmetic.** `py/charge_life.py` runs the token machine without a tape. With missing left blocks
counted as 0 (the blank end), the rules and their step counts are:

| point | case | next point | steps |
|---|---|---|---|
| D | c odd | push ((c+1)/2, g-1); S with c = 1 | c+5 |
| D | c even | pop b2, b3; push (c/2, g-1); D with c = b3+3, g = b2+1 | c+9+b2 |
| S at (k, blank) | | close c+1; D with c = 2k, blank | 2k+2 |
| S at (k, 2) | | close c+1; S with c = 2k-1 at the next chain | 2k+1 |
| S at (k, z), z >= 4 | | close c+1; D with c = 2k, g = z-3 | 2k+2 |
| S at (k, 3) | | **halt** | |
| S at a defect (k, 0), k >= 2, then (k2, z2) | k2 >= 2 | D with c+4, g = 2k-3; next chain (k2-1, z2) | 4k |
| | k2 = 1, blank after | D with c+4, blank | 4k |
| | k2 = 1, z2 finite | D with c+4, g = 2k-2+z2 (**even: the law breaks**) | 4k |
| S at a defect (1, 0), then (k2, z2) | | pop b2, b3; D with c = b3+3, g = b2+1; next chain (k2+(c-1)/2, z2) | c+9+b2 |

A push with g = 2 joins the chain to the next one, and g = 1 pushes a defect. `python3 py/charge_life.py check 3e8`
compares every step with the tape replay of `py/token_machine.py`: 19,342,451 macro steps, no difference (the
k = 1 defect case never occurs in the run and was checked separately on hand-made tapes).

**Lean** (`lean/Tokens.lean`, kernel, no library): the token machine as a function `Tok.step`; `good_step`: from a
configuration with closed blocks even, gaps even, c odd at S and g odd at D, one step gives such a configuration again
or starts from the shape `Danger` (S at a defect (k >= 2, 0) whose next chain is a lone 1 followed by a finite gap);
`good_no_halt`: such a configuration does not halt at the next step. So, given the token replay (checked, not
proved), **the machine can only halt after reaching Danger**; the whole parity law is the statement "Danger never
happens".

**Charges.** Call a token *charged* when its length is in the irregular class: a closed block 0 mod 4 (including the
missing blocks beyond the left end), an even chain, a gap 0 mod 4 (a defect included), an open block 3 or 0 mod 4
at D (3 at S), a head gap 1 mod 4. Every rule hands the charge of one input token to one output token (lemmas
`ch_*` in `lean/Tokens.lean`), so charges are conserved, with one source and three sinks. The life-cycle table:

| a charge on | goes, by rule, to | value |
|---|---|---|
| closed block b (0 mod 4) | popped as b3: open block at D | c = b+3 |
| | popped as b2: head gap | g = b+1 (b = 0 gives g = 1) |
| open block at D, c = 3 mod 4 | D, c odd: pushed chain | k = (c+1)/2, even |
| open block at D, c = 0 mod 4 | D, c even: pushed chain | k = c/2, even |
| open block at S, c = 3 mod 4 | S closes it: block | b = c+1 (0 mod 4) |
| | S at a defect: open block at D | c+4 |
| even chain k | S, z = 2: open block at S | c = 2k-1 |
| | S, z >= 4 or blank: open block at D | c = 2k |
| | S at it as a defect's chain: head gap | g = 2k-3 |
| head gap g = 1 mod 4 | pushed: gap | z = g-1 (g = 1 gives a defect) |
| gap z = 0 mod 4, z >= 4 | S: head gap | g = z-3 (z = 4 gives g = 1) |
| defect | S: the next chain on the right | k2-1 (its parity flips) |

- **Source:** a pop beyond the left end (a missing block, length 0).
- **Sinks:** a defect reaching an even chain (k2-1 is odd: the two charges annihilate); the right end (a defect
  before the last chain when that chain is a lone 1); the k = 1 defect case (never seen).

What one charge does, from `python3 py/charge_life.py run 2e10` (12 minutes): it is born when the head pops past the
left end as b3, so the open block is 3 and the chain pushed is 2. It then bounces at the left end, closed as a block of
4, then 8, then 12 (the left-end staircase of the earlier notes: the same charge, one bounce per lap), and is carried
back and forth as an even chain and a 0-mod-4 block. Once it is popped as b2 it becomes a gap of the same length in
the right side. That gap loses 4 at every visit of the head, becomes a defect, and the defect hands the charge one
chain to the right (k2 -> k2-1). The charge comes back left as a 0-mod-4 block, or travels on to the right end. In
2·10^10 steps (1,290,322,168 macro steps): 58 charges (57 born at the left end, 1 at the start), 26 pairs annihilated
by a defect meeting an even chain, 5 absorbed at the right end, 1 alive at the end; lifetimes 99 to 3.2·10^9 steps; at
most 4 alive at once (sampled in 3·10^8 steps). The rows of the table were used 1 to 1,284 times each.

**Where Danger would come from.** A lone 1 with a finite gap that is not the last chain (call it a *scar*) is made only
when a defect meets a chain of exactly 2 (an annihilation that leaves `k2-1 = 1`). This happened 3 times in 2·10^10
steps, leaving scars with gaps 10, 2 and 2. A scar lasts until the head reaches it with gap 2 (S closes it into a
block); every earlier visit takes 4 off its gap. Danger needs a defect pushed directly left of a scar, which happens
exactly when a charge comes to rest there: a head gap g = 1 mod 4 next to the scar (popped block b2 = 0 mod 4, a
missing block at the left end, or S arriving at the scar with c = 3 mod 4, whose closed block 0 mod 4 is popped at
once as b2), or a defect with a 2-chain. Random one-step tests (`py/charge_closure.py` and the project notes) confirm
that "no charge directly left of a scar" is not inductive on its own: it fails exactly through these arrivals. So the
parity law is the statement that **no charge reaches a scar before the scar is closed**, a race between the rare
charges (born only at the left end) and the few visits a scar survives.
At the stops where a scar existed (981 sampled stops in 2·10^10 steps), a charge was somewhere left of it at 173, never more than one; in the closest case the scar was the first chain right of the head, with gap 2 (the next visit closes it), and the charge was a left block.

**A closed set over charge skeletons does not saturate.** `py/charge_closure.py 8 2 10 2000` abstracts a
configuration to its sequence of charged tokens and lone 1s (lengths exact up to 8, else mod 4), with the runs of
generic tokens between them counted 1 or "2 or more", seeded with 2,000 real macro points. In 28 minutes it expanded 19,000,000 abstract configurations (28.2 million
seen) without reaching Danger, an odd gap or a halt, but it does not saturate: the skeletons keep growing (79,930
successors cut at 10 items). The abstraction does not count the visits a scar has left, so it is not expected to close.

## Planted scars (14 December)

Brainstorm item 19 asked to turn the life-cycle table into a closure proof. The race turns out not to be won by
structure. `c/plant.c` is the token machine in C (the arithmetic rules above, with the TM step costs; it reproduces
the scar births of the 2·10^10 run at steps 137,524, 72,148,456 and 5,052,416,949). At every real event where S
stands at a defect (k >= 2, 0) followed by a chain (k2 >= 3, z2 finite), it copies the configuration, sets k2 = 2
(so the defect annihilates there and leaves a scar (1, z2), as a real birth does) and follows the copy until the
scar closes or Danger. `./plant 1.3e11 2e8 dump.txt` (about 25 minutes):

- The real run to 1.3·10^11 macro steps, **2,014,990,151,678 steps**: no Danger, no halt (token rules, which were
  checked against the tape to 3·10^8 steps). No scar is born after step 5,052,416,949.
- 1,043 planted scars: 1,014 closed, **11 reached Danger**, 18 still open after 2·10^8 macro steps. Danger came
  13 to 5,181 macro steps after planting when a third charge sat next to the birth (usually an even defect chain),
  and 41,623 to 33,971,805 macro steps after planting when a charge had to travel to a long-lived scar. Where no
  other charge was next to the birth, 2 of 1,011 planted scars reached Danger.
- **10 of the 11 planted configurations halt on the real machine** (`py/plant_tapes.py` turns them into tapes,
  `c/tmfrom.c` runs them in state C at the head), 2,444 to 1,191,114,144 steps later. The 11th planted a gap of 0
  (a `1 1 1`, not Danger proper) and runs 2·10^10 steps without halting. Each planted configuration is a real one
  (at steps 137,272 to 186,284,397,328) with one alternation `1 (0 1)^(k2-1)` right of the head cut to `1 0 1`.

So a reachable configuration and a halting one can differ by a few deleted `0 1` pairs at the moment a defect
passes. A closed set that excludes the halting ones would have to know where every charge is relative to every
scar, so no local or regular invariant (CTL, n-gram, charge skeleton) is expected to prove the law. An n-gram
closure over charge skeletons (windows of 2 and 3 items, project notes) indeed keeps growing without a fixpoint.
The parity law holds in the run because scar births are rare and thinning (3 by 5·10^9 steps, none in the next
factor of 400) and each one carries a hazard of about 1%.

## Next steps

The planted scars (above) show that the race between charges and scars is not won by structure, so the two routes
of 9 December (bound the births, or a closed set with a visits-left counter per scar) would need the exact
position of every charge. What can still be measured: whether scar births go on at all (a longer token run with
`c/plant.c`, with the longrun tool), and the hazard of births that look like the real ones (two of the three real
births came 14 and 22 macro steps after a defect whose chain k was even, a charge cluster). If births stop, the
machine never halts but no proof is in sight; if they go on at a rate like log t with a hazard near 1%, it halts at
an astronomically late time. Thread notes and tools: project folders `parity-law/`, `lifecycle/` and
`planted-scars/`.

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
