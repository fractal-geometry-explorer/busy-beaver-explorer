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

Open. Lean: the halting configurations and bounded runs (`lean/Blank.lean`); the halting context `C> 0 1`, four contexts that lead to it and 7 shift rules (`lean/Rules.lean`, kernel); the converse, every configuration that halts 1, 2 or 3 steps later (`lean/HaltPred.lean`, kernel); a halt from blank tape is the same as reaching `B> 0 0 1` (`lean/OnlyWayIn.lean`, kernel). On the token machine (`lean/Tokens.lean`, kernel): the parity law can break only through one shape, a defect followed by a lone 1 and a finite gap; the irregular lengths move as conserved charges (section "The charge life cycle"), so the law is one race between charges and rare lone 1s. Scars planted at real defect events reach that shape about 1% of the time and then halt on the real machine, so the race is not won by structure (section "Planted scars"). No potential in two counters (visits a scar has left, distance of the nearest charge) is kept by the token rules, and at step 1,876,022,816,647 the run had three charges in one place, one chain length away from that shape (section "The race as two counters"). The token machine has run to 10^15 steps with no halt and never in that shape (section "The long run"). From random starts that obey the same parity rules it does halt, at a rate that grows from 0.6% to 1.9% per factor of 10 in steps (section "How often random starts halt"), so the machine probably halts, far beyond any run. C: no halt in 20,000,000,000 steps; the gap-parity law (below) holds in 3·10^9 steps.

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
(`halt_pred_2`), which never occurs in the run, since the cell left of D is always 1 (`D_left`, `lean/OnlyWayIn.lean`). So
the machine halts from blank tape **if and only if the run reaches `B> 0 0 1`** (`halts_blank_iff_B`, kernel).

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
- `lean/OnlyWayIn.lean`: `B> 0 0 1` is the only way into the halt from blank tape (`halts_blank_iff_B`).
- `lean/rules.py` writes `lean/Rules.lean` (the halting contexts and the shift rules, proved by `bbtools.symtm`):
  `cd lean && python3 rules.py > Rules.lean`.
- `c/gaps.c`: the gap-parity counts, `./gaps M 3000000000` (about 30 s).
- `c/at.c`: the tape each time the head is in a state on a symbol, `./at M 300000000 E 0 1000`.
- `c/grammar.c`: the refined side grammars checked on the run, `./grammar 1000000000` (about 5 s).
- `py/token_machine.py`: token parse and one-step replay of the run (section "The token machine").
- `py/charge_life.py`: the token rules as arithmetic (`check N`) and the charge tracker (`run N`), section "The charge life cycle".
- `py/charge_closure.py`: the closed set over charge skeletons, `python3 py/charge_closure.py 8 2 10 2000`.
- `lean/Tokens.lean`: the token machine, `good_step`, `good_no_halt` and the charge table (`ch_*`).
- `lean/Replay.lean`, `lean/Law.lean`, `lean/Long.lean`, `lean/Leg*.lean`, `lean/check_long.sh`, `c/legs.c`, `py/legs.py`: section "The block rules are the machine, in Lean".
- `c/plant.c`: the token machine in C with scar planting, `./plant 1.3e11 2e8 dump.txt` (about 25 minutes); `py/plant_tapes.py dump.txt` turns the planted configurations that reached Danger into tapes and `c/tmfrom.c` runs them on the machine, `./tmfrom 20000000000 < tapes.txt` (section "Planted scars").
- `py/race_counters.py` and `c/race.c`: the two-counter record of scar lives, the search for a linear potential, and the scan of every real stop at a defect (section "The race as two counters"; commands in the file headers).
- `c/hunt.c` and `py/hunt_verify.py`: the same scan with checkpoints, `LR_CKPT=dir ./hunt 1e15`, and the checkpoint check (section "The long run").
- `c/ensemble.c` and `py/start_tapes.py`: the halting rate from random starts, and those starts on the machine itself (section "How often random starts halt").
- `c/repeats.cpp`: how much the token run repeats itself, `./repeats phrases 16777216`, `./repeats words 2e9`, `./repeats digits 6` (about a minute each; section "Why the run cannot jump").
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
| | k2 = 1, z2 finite | D with c+4, g = 2k-4+z2 (**even: the law breaks**) | 4k |
| S at a defect (1, 0), then (k2, z2) | | pop b2, b3; D with c = b3+3, g = b2+1; next chain (k2+(c-1)/2, z2) | c+9+b2 |

A push with g = 2 joins the chain to the next one, and g = 1 pushes a defect. `python3 py/charge_life.py check 3e8`
compares every step with the tape replay of `py/token_machine.py`: 19,342,451 macro steps, no difference (the
k = 1 defect case never occurs in the run and was checked separately on hand-made tapes). The case k2 = 1 with a finite
gap never occurs in the run either. Its gap was given as 2k-2+z2 until 24 December, which is 2 too long; 2k-4+z2 is
checked against the tape in 15 runs by `py/start_tapes.py`. Every earlier count stops at this case, so none changes.

**Lean** (`lean/Tokens.lean`, kernel, no library): the token machine as a function `Tok.step`; `good_step`: from a
configuration with closed blocks even, gaps even, c odd at S and g odd at D, one step gives such a configuration again
or starts from the shape `Danger` (S at a defect (k >= 2, 0) whose next chain is a lone 1 followed by a finite gap);
`good_no_halt`: such a configuration does not halt at the next step. So, given the token replay (proved since 27 December, `lean/Replay.lean`), **the machine can only halt after reaching Danger**; the whole parity law is the statement "Danger never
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
  proved in Lean since 27 December, `lean/Replay.lean`). No scar is born after step 5,052,416,949.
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

## The race as two counters (23 December)

Brainstorm item 9 of 23 December asked to model the race between a charge and the head at a lone 1 as two
counters and to search for a potential with `tools/py/budgetlp`. Outcome: **no proof.** A linear potential fits
everything recorded, but the token rules do not keep it, and at step 1,876,022,816,647 the real run was a single cell away
from a tape that halts.

**The two counters.** For a scar (an interior lone 1 with gap z): v = (z − 2)/4, the visits of the head it still
survives, and d, the number of token slots between the scar and the nearest charge on its left (gap, chain, gap,
chain, ..., head gap, open block, closed blocks; the missing blocks beyond the left end count as charged, so d is
finite). Danger is the state d = 0: a charged gap directly left of the scar. A charged open block arriving at the
scar (d = 1) is fatal when v >= 1 and harmless when v = 0. `py/race_counters.py lives` records (v, d) at the birth
and at every visit of 1,043 planted scars (the dump of `c/plant.c`) and of the three real ones.

**A potential fits the record.** `py/race_counters.py fit` tries every a·d + b·v + c >= 0 with |a|, |b| <= 30 that
is true at the real states, false at Danger and kept by each of the 425 distinct recorded steps
(v, d) -> (v', d') of 984 lives (62 planted lives left out: 55 longer than 3·10^6 stops, 7 scars whose own gap is charged). 300
pass; the simplest are **d >= 4v + 1** and d >= 5v + 1. The real scars have (v, d) = (2, 11), (2, 12), (1, 12),
(0, 9); (0, 28), (0, 29); (0, 43), (0, 44). `budgetlp`'s `separate` finds no inequality that splits the states of
closed lives from the states of lives that reach Danger: (v, d) = (3, 9) occurs in both.

**The rules do not keep it.** `py/race_counters.py induct` takes each planted birth with v >= 1 and charges one
more left block (b -> b + 2) at d = 4v + 1, ..., 4v + 10, where the bound holds. Of 3,182 such
configurations (lives cut at 3·10^5 stops), 284 reach Danger and 539 break the bound. The
distance to a charge is not a counter the rules respect: one trip of the head between two visits can bring a
charge from 15 slots away, or from the left end, which the real run touches on every trip during the one real
scar life with v > 0 (the first, born at step 137,524). So the fit above reflects how few charges were near a
recorded scar, not a law, and a proof would again need the position of every charge, as in "Planted scars".

**What the real run shows** (`c/race.c`, `./race events 1.3e11`, all 1,098 stops at a defect up to step
2,014,990,151,678):
- The next chain has a finite gap at 1,046 of them, and at 649 of those it is a chain of 3.
- The defect's own chain k is even (a second charge) at 18 events. Three of these meet a chain of 3 with a finite
  gap, and those three are exactly the three scar births: the defect turns the 3 into a 2, comes back, and the
  second meeting leaves the lone 1. So these three scars were born when a pair of charges crossed a chain of 3 (the
  two charges need not arrive together: see the fourth scar in "The long run").
- The open block is charged (c = 3 mod 4, a third charge) at 4 events. The five real visits to a scar all had
  c = 1 mod 4.
- **Both at once happened once: step 1,876,022,816,647** (stop 121,034,401,127): c = 15, defect chain 10, and after
  it the last chain of the tape, 17 ones before the blank end. Three charges in one place. Nothing came of it
  because the next chain was the end chain.
- The same configuration with that last chain cut into a chain of 3, a gap and the rest (`3 2, 13`; `3 6, 11`;
  `3 10, 9`; `3 2, 3 2, 9`; `./race follow 4e10`): in all four a scar is born 317,455,206 stops later with an
  even defect chain, so with a charged gap beside it, and Danger follows 11,923,368,732 stops
  (184,812,928,270 steps) after the cut. The first variant is the real tape
  with a single 1 removed from the last alternation; started there (`py/plant_tapes.py`, `c/tmfrom.c`) **the real
  machine halts after 184,812,931,886 steps**.

So the halting question for this machine now reads: does a group of three charges ever cross a chain of 3 away
from the right end (or does a charge reach a longer-lived scar in time)? Each ingredient occurs in the run.
Stops at a defect come at 130 to 330 per factor of 10 in steps, pairs at 1 to 4, and the one triple so far sat at the right end, where 9 of
the 18 pairs were. This is a count, not a rate estimate: one event is too few for one.

## The long run (24 December)

`c/hunt.c` is the scan of `c/race.c` with checkpoints; `LR_CKPT=dir ./hunt 1e15` logs every stop at a defect, every
visit to a scar, Danger and a halt, and `py/hunt_verify.py` checks a checkpoint (shape, block and gap parities).
**No Danger and no halt up to step 1,000,000,000,000,025** (64,516,133,226,686 stops, 2 to 10·10^9 steps per second; the run
stopped there on 25 December, at its target). This is a run of the token machine, whose rules are proved in Lean since 27 December (`lean/Replay.lean`). It answers three questions asked on 23 December.

- **Do scars keep being born? Yes, five so far**, at steps 137,524, 72,148,456, 5,052,416,949, 4,136,645,775,715 (gap 6)
  and 31,292,405,146,860 (gap 2). All closed with no charge beside them.
- **Is a scar always born from a pair arriving together? No.** The fourth was not. At step 4,133,729,300,167 a single
  charge met a chain of 3 with a gap of 14 and left a chain of 2. The head's visits took the gap to 10 and then 6, and
  2,916,475,548 steps later a second charge arrived and left the lone 1. So the rule is: a scar is born when a charge
  reaches a chain of 2, which is itself a charge at rest, and a long gap after the chain gives the second charge time.
  In the other four births the two charges came at most 78,000 steps apart.
- **Do three charges meet away from the right end? Yes, once**, at step 31,291,792,309,902: open block c = 15,
  defect chain 2, next chain 5 with gap 2, three chains from the right end. The chain was 5 and not 3, and no Danger followed. The fifth
  scar was born 612,836,958 steps later, again three chains from the right end, with no charge on its left.

| | up to 2.01·10^12 | up to 10^15 |
|---|---|---|
| stops at a defect | 1,098 | 2,267 |
| next chain has a finite gap | 1,046 | 2,198 |
| ... and is a chain of 3 | 649 | 1,400 |
| own chain even (pair) | 18 (9 at the right end) | 29 (14 at the right end) |
| open block charged | 4 | 8 |
| both (triple) | 1 | 2 |
| scars born | 3 | 5 |

Stops at a defect come in bursts: none between 1.16·10^14 and 2.88·10^14, then 402 up to 3.43·10^14, a single one (at
6.21·10^14) up to 9.84·10^14, and 33 after that. No pair of charges was seen after 2.98·10^14.

## How often random starts halt (24 December)

`c/ensemble.c` follows the token machine from random starts that obey the parity law: 20 closed blocks of length 2 mod 4,
an open block, and D before blank tape. 4,679 starts were followed: 3,447 to 10^10 steps (`./ensemble SEED 1600 1e10 20`,
seeds from 11000000, 12000000 and 13000000) and 1,232 to 10^11 steps (`./ensemble SEED 1480 1e11 20`, seeds from
100000000 + 1000000 b + 100000 w, b = 1..4, w = 1..3). All Danger times differ.

| steps | starts | reach Danger | defect stops per start | pairs | scars born |
|---|---|---|---|---|---|
| 10^5 to 10^6 | 4,673 | 26 (0.56 ± 0.11%) | 4.6 | 0.13 | 0.10 |
| 10^6 to 10^7 | 4,648 | 45 (0.97 ± 0.14%) | 38 | 0.87 | 0.20 |
| 10^7 to 10^8 | 4,604 | 33 (0.72 ± 0.12%) | 86 | 1.8 | 0.32 |
| 10^8 to 10^9 | 4,572 | 54 (1.18 ± 0.16%) | 130 | 2.1 | 0.43 |
| 10^9 to 10^10 | 4,519 | 72 (1.59 ± 0.19%) | 178 | 2.3 | 0.54 |
| 10^10 to 10^11 | 1,153 | 22 (1.91 ± 0.41%) | 228 | 2.3 | 0.61 |

(Six more reach Danger before 10^5 steps.) The run from blank tape has 131, 145 and 174 defect stops in the last three ranges,
so it looks like one of these starts, a little on the quiet side.

- **Danger halts, unless one more charge is there.** At 247 of the 258 the defect chain k is odd and the scar's gap is 2 mod 4:
  all 247 halt. The merged gap 2k-4+z2 is then 0 mod 4, the chain is pushed with a gap of 3 mod 4, and each visit takes 4 away
  until it is 3. At the other 11 (k even, or a gap of 0 mod 4) none halted within the limit.
- **On the real machine:** `py/start_tapes.py` replays 15 starts that reach Danger (of the same kind with 4 blocks) on the Turing machine and
  compares the whole tape with the tokens. All 15 halt, 1,188 to 14,284 steps after the start.
- **Consequence (heuristic).** The rate per factor of 10 does not fall; it grows with the number of scars. If it
  stayed at 1.9% the median halt would be near 10^50 steps; if it keeps growing in step with the scars, near 10^28 steps. Either way the sum diverges, so the parity law is probably false in the end, and no proof
  of non-halting should be expected. The chance of a halt between 10^15 and 10^16 steps is about 2 to 3%.
  This treats the run from blank tape as a typical start. Starts with 4 blocks are too few to be independent (many
  become the same run), so they are used only for the tape check.

## Why the run cannot jump (25 December)

A halt is expected somewhere between 10^28 and 10^50 steps, so the run would have to jump over long stretches at once. Three
measurements (`c/repeats.cpp`, started after 2·10^9 stops of the run from blank tape) say that jumps of the kinds we know do
not get there.

- **Little is repeated.** Write down which rule applies at each stop and cut that list into pieces, each the longest stretch
  that has occurred before (a loop of any count is one piece). In 16,777,216 stops the token machine needs 65,228 pieces,
  257 stops long on average; a binary counter needs 46. The number of pieces grows like n^0.83. Continued to 10^50 steps, that
  is about 10^39 pieces, and each piece costs at least one jump.
- **A table of jumps grows too fast.** One list of n rules fixes one jump that holds for all lengths. The effective number of
  different lists is 2.5·10^6 for n = 256, 1.9·10^9 for n = 1,024 and about 6·10^10 for n = 2,048 (126 equal pairs), so it
  grows about like n^5. A table that fits in memory (10^9 jumps) would skip about 1,000 stops at a time, which by our estimate
  makes the run at most 10 times faster.
- **No formula in one length.** Make one token longer in steps of 4 and count the stops until the head leaves the six tokens on
  each side: the count follows no simple formula. One gap gives 61, 133, 285, 461, 925, 1,421, 1,957, 2,077, 3,453, 4,845 and
  one block 136, 280, 168, 120, 120. All lengths on the tape at 10^15 steps are at most 22, so loops that count a length down
  are short as well.

This is evidence against loops, tables of remembered stretches and formulas in a single length. It does not prove that no
shortcut exists: a hidden arithmetic law of the whole tape would be one, but nothing measured so far points to it.

## Next steps

A proof of non-halting is not the likely end any more. The halt hunt
(`c/hunt.c`) is finished at 10^15 steps; the next factor of 10 would take about two weeks on one core for a 2 to 3% chance.
A faster run by jumps was tried and does not work (section "Why the run cannot jump"). A second check of the heuristic would be the rate at 10^12 to 10^13 steps from random starts. Thread notes and tools: project folders `parity-law/`,
`lifecycle/`, `planted-scars/` and `two-counter-race/`.

## One table, two starts (25 December 2026)

Started in state F (not A), the table of [`1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF`](../1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/README.md) follows this machine's run, except for a few extra steps where the tables differ. This is an observation: no exception in 10^8 steps, no proof.

So rules proved for one run can be reused for the other. The two starts differ, and the runs did not meet in 5·10^8 steps, so this does not
tie the two halting questions. All pairs of this kind: [`two-starts`](../two-starts/README.md).

## The block rules are the machine, in Lean (27 December 2026)

Until now the token machine was tied to the Turing machine by a check over 3·10^8 steps. Now it is proved (kernel only).

- `lean/Replay.lean`: the token machine again, in a form that compiles to fast code (`next`: one move and its number of steps). `next_sound`: from every configuration of blocks, gaps and chains for which there is a move, the Turing
  machine makes exactly that move in exactly that number of steps. The step counts are those of the table in "The charge life cycle".
- `lean/Law.lean`: `no_halt_without_danger`. If the run from blank tape never comes to the shape *danger* (C on a chain of two or more ones that touches a lone 1 with a gap behind it), the machine never halts. This is the parity law of
  `lean/Tokens.lean`, now a statement about the machine itself. The converse is not proved: in the simulations nearly every danger leads to a halt.
- `lean/Long.lean`: **no halt within 1,115,995,988,860 steps** (before: 10^9). Nine legs of 8·10^9 moves each (`lean/Leg1.lean` to `lean/Leg9.lean`), evaluated by compiled code (`native_decide`), about 15 steps a move. `c/legs.c` and `py/legs.py` write the legs;
  the C program only suggests where each leg ends, Lean computes every leg itself. Check: `lean/check_long.sh` (about an hour of processor time, two legs at once).

So the C runs of the token machine, up to 10^15 steps, now rest on the C code alone and no longer on the token rules.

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
