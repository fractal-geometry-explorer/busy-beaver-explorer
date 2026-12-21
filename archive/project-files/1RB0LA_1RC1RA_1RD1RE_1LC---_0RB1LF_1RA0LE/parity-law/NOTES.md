# Parity law of the 0-runs: 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE (thread notes, 7 December 2026)

Work item 5 of `leads-50-20261207/LEADS.md`. Outcome: **no proof**. The law is not a local fact that a
parity-aware closed tape language captures; it is equivalent to non-halting and leans on a mod-4 structure of the
whole tape. Everything below is reproducible from the files in this folder.

## 1. The law is a statement about the tape (no states needed)

During a right sweep A always reads a cell after B read a 1, and B a cell after A read a 0. So A always stands on the
first cell of a 0-run, and B on the second cell of a 0-run that A just entered. "A finds 1 or an even run, B finds 1
or an odd run" is therefore the same as: **every 0-run right of the head that a sweep enters has length 1 or even**.
Sampling every configuration (`c/st.c`, `c/gram.c`): internal 0-runs right of the head are 1 or even except the run
next to the head cell while A erases (it grows one cell at a time).

A B that enters a 0-run after `E0 -> 0RB` (E's own 0 behind it) is not counted by the law and needs nothing: E takes
the first cell of a gap, so B, C, D fill three more and the rest is again even.

## 2. Why it holds (mechanism, by hand)

Notation: s = the last separator (single 0) left of the head.

- Right sweeps started by E (`E0 -> 0RB` at s) keep A on cells of the parity of s: the open left run is odd in A,
  even in B. A sweep started by F (`F0 -> 1RA`) erases at once.
- A at an even gap G >= 4: A, B, C, D fill four cells, D turns, the rest G - 4 is even. G = 2: A, B fill it, C reads
  the next 1, E writes a new separator and the sweep goes on (no turn).
- Left sweep E/F over the solid block s+1..t: E reads s when the block is even (then `11 0` and a new sweep), F reads
  s when it is odd: F writes 1 on s, A erases s+1, s and the whole previous block b back to its separator s', writes 1
  there, B, C, D fill s'+1..s'+3, D turns, and the left sweep over b'' + 4 (b'' the block before s') ends at E.
  **The gap left behind is s'+4..s+2, of length exactly b.** So even left blocks give even gaps.
- A on the second 1 of a `11` defect (after B): erases back to s, refills three, and leaves a gap of p - s - 2, even
  because A is on the parity of s.

So the law follows from: (a) all closed left blocks even, (b) the sweep alignment above, (c) no configuration in which
these local rules meet a pattern they do not cover. (c) is where it gets hard: the abstract runs below reach
patterns such as `11 0 11` (two defects 3 apart) that never occur, and from them odd gaps.

## 3. Stronger empirical facts (all at 10^8 to 10^9 steps, sampled; no exception)

Right of the head, beyond the head cell (`c/gram3` = gram.c with refined grammar, `c/r11c.c`, `c/dd.c`, `c/pat.c`):
- 0-runs have length 1 or even; 1-runs have length 1 or 2 (a 2-run = a "defect" `11`).
- every defect has a single 0 on each side (or the tape end after it);
- inside a segment (a stretch with no 00), the first defect is at an even offset from the segment start, and two
  consecutive defects are an odd distance apart, at least 5 (seen: 5, 13, 19+); so `11 0 11` never occurs;
- a gap of length 0 mod 4 (4, 8, 12) is never followed by `1 0 1 1` (a gap of exactly 4 followed by `1011` would make
  `11 0 11` when filled); gaps 2 mod 4 are (45 / 31 / 13 times for 2 / 6 / 10 in 5·10^7 steps);
- all violations of this refined grammar are at the head cell itself: A erasing next to an odd run, and C/F on
  `111` or `11 0 11` that includes the head cell.
Left of the head (`c/gram.c`): blocks of even length separated by single 0s, with no exception at any distance.

Mod 4 (`c/m4.c`, `c/m4b.c`, 10^9 steps): blocks and gaps are 2 mod 4 except a few "irregular" ones (0 mod 4): 0 or 1
per side in 99.99% of samples, up to 3 on the right; they sit mostly within 3 items of the far ends but drift inward
(idx >= 11 from the end in about 0.1% of samples). Defects come from filling a gap that was 0 mod 4 (the last 4 cells
are filled exactly, so D's 1 touches the next segment).

## 4. Closed-language searches that fail (all from blank tape, closure test of tools/lean/TM/CTL.lean)

`ctl/explore.py`: forward closure of the CTL abstraction (state, left automaton state, right automaton state) with
automata given as inward DFAs, escapes counted as failures (an early version dropped them silently; fixed and checked
against `bbtools.ctl.check`).
- `windowed` / `windowed2`: a parity grammar (left: even blocks, single-0 separators; right: 0-runs 1 or even, 1-runs
  <= 2) times an exact window of 0-8 cells per side, window cells exempt or checked: every combination fails.
- `windowed3` with the refined right grammar of section 3 (defect neighbours, no `11 0 11`) and only the head cell
  relaxed (`ctl/g5.py`): windows 0-7 left, 1-7 right, all fail. Typical failure: the window forgets that a gap was
  exactly 4 or that the far side is the tape end, and rebuilds `gap4 1 0 11`, which then fills to `11 0 11`.
- `ctl/g6.py` (right: only "0-runs 1 or even", 1-runs free): fails at all windows tried.
- `tw/tw.py`: run-length windows (K nearest runs exact below T, parity above) over the same token grammar, K 1-4,
  T 3-6: fails.
- `tk/tk4.py`: run-token k-gram languages learned from the run (`tk/collect4.c`, lengths exact below T, mod 4 above),
  K 2-3, T 3-7: fails. The gram set from 10^9 steps equals the one from 10^8, so the failures are imprecision of the
  abstraction, not rare real patterns.
- Earlier (holdouts/satctl.json): no DFA closed tape language with <= 11 states per side, no NFA one with <= 6.

## 5. What a proof needs

An invariant that carries, besides the parity of every gap and block: the mod-4 class of gaps (or at least "gap 0
mod 4 is never followed by a segment whose first defect is at offset 2"), the spacing of defects inside segments
(odd, >= 5, first at even offset), and a bound on how irregular items interact. Two routes:
1. a closed language over run tokens whose automaton tracks gap mod 4 and "distance to the next defect" inside the
   segment (mod 2, capped), with the near-head part exact; the explorer here takes any such inward DFA;
2. a macro-level proof: write the round (right sweep to a turn, left sweep back) as rewriting rules on token lists
   (the five cases of section 2) and prove the token-level invariant by induction, then the rules in Lean with
   `bbtools.symtm` (block lengths as variables).
Either way the law is the whole question for this machine (halting = the law breaking), not a side lemma.

## 6. Follow-up: the mod-4 / defect-distance automaton (7 December, second session)

`mod4/chk.py` is an inward checker for the right side (head cell exempt) with: 1-runs <= 2; a defect `11` with a
single 0 on each side (or the blank end after it); closed 0-runs 1 or even, length tracked mod 4; consecutive defects
in a segment an odd distance >= 5 apart; the first defect of a segment at an even offset from its left end; and a gap
of length 0 mod 4 must be followed by a segment that starts `1 0 1` but not `1 0 1 1` (a lone 1 before the blank end
is allowed). `mod4/val.py` checks it on the real run: no violation in 81,082 samples of 3·10^6 steps (42 checker
states). As before, `gap4 1 0 0` occurs in the run (124 times in 5·10^7 steps) but only with the blank end after the
lone 1, which the checker keeps apart.

Results (`mod4/run.py`, `mod4/run2.py`): with the parity grammar on the left times windows of 0-3 cells, 46-80
failures; with run-length windows on the left (1-2 nearest closed blocks, lengths exact below 6-14 and mod 4 above),
256-4600 failures. **Still no closure.** The first failure of the best run is new and instructive: a cascade erases a
left block whose length the left automaton only knows mod 2 (or mod 4 with an arbitrary class), the gap it leaves is
0 mod 4, and the segment after it then breaks the gap rule. So the right-side rules depend on the left blocks' lengths
mod 4 at the moment they are erased. In the run, left blocks are 2 mod 4 except a few irregular 0-mod-4 ones, mostly
within 3 blocks of the left end but sometimes deep inside (index >= 11 from the end in about 0.05% of samples), so
"all blocks 2 mod 4" is false and a closed invariant must say when an irregular block may be erased and what then
stands to its right. That is the next unknown; it is not a quick test any more.

## 7. Pointer (from the item-35 thread, 7 December)

`/mnt/project-files/rcs-item35/rcs/rcs.py` (rule-level closed sets over symtm steps, run from tools/py/rcs) on this
machine: words=1,0 P=4 N>=5 (or words=1,0,01,10 P=4 N=3 RAD=8) reaches no abstract halt in up to 2.1 million
configurations but never saturates; N<=4 lets a fake short right end halt. Details in
`/mnt/project-files/rcs-item35/rule-level-closed-sets.md`. Consistent with sections 4-6: the missing piece is the
mod-4 class of each left block at the moment a cascade erases it.

## 8. Cascades in the run (check-in, 7 December 08:55 UTC)

`c/casc.c`, 2·10^9 steps, at each end of an erase (A reads 0 after A): the erased block b is 2 mod 4 32,255,745 times
and 0 mod 4 337 times. After a 0-mod-4 gap the next segment starts `1 0 1 0` (334) or is a lone 1 before a gap (3),
never `1 0 1 1`; after a 2-mod-4 gap, `1 0 1 1` occurs once and a lone 1 eleven times. So the gap rule of section 6 holds
at every cascade; what is missing is a reason, i.e. an invariant tying an irregular left block to the alternation
that will stand right of it when it is erased.

## 9. Where irregular blocks come from and why the bad cascade does not happen (7 December, 09:xx UTC)

- `c/irr.c` (3·10^8 steps): a closed left block is 0 mod 4 in 1,496 of 14.5 million separator writes. Most are the
  left-end staircase `(1 1 0)^i 1^(4i)` (blocks 4, 8, 12 right after i blocks of 2); a few form deeper (e.g. step 1663).
- The only way a cascade leaves a 0-mod-4 gap followed by `1 0 1 1` (section 6) is: the odd block swept by E/F has
  length exactly 5 and its last cell is a D that filled a gap of exactly 4; that needs a sweep started by gap-2
  absorption to meet `_2_ 1 0 1 _4_`. `c/g2.c`: A never meets `0 0 1 0 1 0 0 0 0 1` in 10^9 steps, and `c/pat.c`:
  the tape never contains `gap(2 or 4) 1 0 1 gap 4` (0 in 2.9·10^7 samples), although `1 0 1 0000 1` occurs.
- `c/pre.c` (5·10^8 steps): segments (stretches between gaps, counted in cells) have length 1 mod 4 in 99% of cases;
  3 mod 4 about 1%; a gap of length 0 mod 4 follows a segment of length 1 mod 4 (652,083) or 3 mod 4 (1,138) and
  never a segment of length 3 cells.
So the needed invariant is about segment lengths mod 4 next to 0-mod-4 gaps (the right side reads like a mod-4 code:
gaps 2, segments 1 mod 4, with rare irregular pairs). Candidate statement to test next: "a gap of length 0 mod 4
is never preceded by a segment of exactly 3 cells and never followed by one starting `1 0 1 1`", added to
mod4/chk.py, plus segment length mod 4 tracked; then rerun mod4/run2.py.
Tested (`mod4/chk2.py`, passes 54,055 real samples): adding "no 3-cell segment left of a 0-mod-4 gap" does not
close either (465-1,780 failures with left run-length windows 1-2). Each added rule lets the abstraction reach new
spurious shapes; the right-side facts are consequences of a global mod-4 bookkeeping between left blocks and right
segments that no local window carries.

## 10. Block-level round model (7 December, third session; tools in `rounds/`)

Snapshots at every D-turn (state D reading 0; `rounds/snap.c`, `rounds/glob.c`, `rounds/blk.c`, `rounds/win.c`,
`rounds/rch.c`, `rounds/irr2.c`). At a D-turn the tape is always

    0^inf  b_m 0 b_(m-1) 0 ... 0 b_2 0 b_1  [0^g]  R  0^inf      (b_i = blocks of 1s, separated by SINGLE 0s)

- Left of the head every finite 0-run has length exactly 1 (11.5 million runs checked, 3·10^7 steps), apart from
  the blank end. So the left side is just a list of block lengths.
- `g` (head gap, head cell included) is 3 mod 4 in 9,670,156 of 9,671,234 D-turns (3·10^8 steps), 1 mod 4 in 1,000,
  2 mod 4 in 78 (only with the blank end right of it), never 0 mod 4.
- Blocks b_2, b_3, ... are 2 mod 4 except rare 0-mod-4 ones; **never odd**. b_1 is 1 or 2 mod 4 (99.99%).
- R, read as chains (1s at step 2, i.e. `1 (0 1)^(k-1)`) separated by gaps z >= 2: generic shape is k odd and
  z = 2 mod 4 (k = b/2 of the block it came from). Rare: even k, z = 0 mod 4, `11` defects.

Exact round rules (D writes 1, C/E/F sweep left over the n = b_1 + 1 solid cells; checked by hand and by
`rounds/inv.py` simulation):
- n even (b_1 odd): E reads the separator, B/C/E/B then A/B re-solidify; result (…, b_2, 2, b_1 + 1 | g - 4 | R) if
  g >= 5. If g = 3, A and B fill and C reads R's first 1, then E: the right-moving scan of R starts. If g = 1, A meets
  R's first 1 and erases leftwards (rare). g = 4 would halt, g = 2 sends B into R.
- n odd (b_1 even): F writes 1 on the separator, A erases b_2 completely, A/B/C refill, D-turn with
  (…, b_4, b_3 + 3 | b_2 + 1 | 1 (0 1)^(b_1/2 - 1) 0^(g-1) R). So the erased block sets the next head gap
  (b_2 = 2 mod 4 gives g' = 3 mod 4) and the old gap is pushed into R as a gap of g - 1 (2 mod 4 when g = 3 mod 4).
- The generic cycle (3·10^8 steps: 4,833,926 + 4,833,591 of 9.67 million rounds) is
  (b_1 = 1, g = 3 mod 4) -> (b_1 = 2, g = 3) -> (b_1 = 1, g = 3); 56 other round types occur, all rare.

So the halting danger is exactly "an erased block b_2 = 3 mod 4" (g' = 0 mod 4 later meets g = 4) or an odd gap
pushed into R; the law reduces to: closed blocks are even, and g is odd when it is pushed. Random tests of the
weaker invariant "left blocks even, g odd, R obeys the law" (`rounds/t2.py`..`t4.py`) fail only through g = 1 with
b_1 odd or the mod-4 coupling between b_1 and the chains of R (e.g. g = 1 with b_1 = 3 mod 4), which the run never
shows. A cell-level CTL that forbids non-2-mod-4 closed blocks (`rounds/ctl_blocks.py`) needs head-end transients
added by hand; a CTL with learned token bigrams (`rounds/tg.py`) is far too weak (it halts in 6 abstract steps).
Next: list where irregular tokens (0-mod-4 blocks, even chains, 0-mod-4 gaps, defects) are created and consumed,
as token rules, and design the left/right languages around those rules.

## 11. Exact token machine (7 December, third session; code in `tokens/`)

Macro points: **D** = state D reading 0 (a D-turn) and **S** = state C reading 1 just after a right move (C at the
first 1 of a chain). At every macro point of the real run the tape parses as

    blank, closed blocks L (single-0 separators), open block of c ones, head, [g zeros if D], chains R, blank

with chains `(k, z)` = k ones at step 2 followed by z zeros (z = 0 is a `11` defect, last z = blank).
`tokens/check_real.py` confirms the parse at every macro point and that one macro step (`macro.step`, concrete TM
simulation from the token config) reproduces the run exactly; `tokens/local.py`: each step pops at most 2 tokens
per side. The rules (read off `tokens/rules.py`):

- D, c odd:  push chain ((c+1)/2, g-1) onto R, go to S with c = 1.
- D, c even: pop b2 and b3 from L, push chain (c/2, g-1), go to D with c = b3 + 3, g = b2 + 1.
- S at chain (k, z): close block c + 1 onto L; then z >= 4: D with c = 2k, g = z - 3; z = 2: S with c = 2k - 1
  (next chain); z = 3: **halt**; blank: D with c = 2k, g = blank.
- S at a defect (k >= 2, 0) followed by (k2, z2): D with c + 4, g = 2k - 3 and R starting (k2 - 1, z2) when
  k2 >= 2 (if k2 = 1 the gap merges: g = 2k - 4 + z2). Short-L and k = 1 defect cases also come from rules.py.

Consequences: chains keep k when they pass through the left side (S closes 2k, D-even pushes k back); a gap z is
reduced by 4 per pass (S gives g = z - 3, D pushes g - 1); the head gap after an erase is b2 + 1. So the parity law
is the token invariant "closed blocks even, gaps z even, g odd at D, c odd at S", provided the places where a gap
is 0 mod 4 (it ends as g = 1 and becomes a defect) and the defects have long enough chains on both sides.
`tokens/inv2.py` (random token configs, one macro step) narrows the side conditions; what remains are the
k-parity-dependent conditions around 0-mod-4 gaps, defects and 0-mod-4 blocks (exactly the "global mod-4
bookkeeping" of sections 6-9, now local at token level). `tokens/ngram.py` runs a token-level n-gram closure
(lengths exact up to X, else mod M) from the real configuration at 10^6 steps; first runs: no halting and no broken
shape, but not yet saturated (mod 8: 11k local configs after 52 rounds; mod 4 with 2- and 3-token windows still
growing).

## 12. Token-level closures and where the irregular tokens live (7 December, third session)

- **Parity is automatic at token level.** In every token-level closure run (below), every abstract configuration had
  closed blocks even, gaps z even, g odd at D and c odd at S. With the rules of section 11 this is clear: closed
  blocks are c + 1 with c = 1 or 2k - 1 (even), the erased block sets g = b2 + 1 (odd), gaps are pushed as g - 1.
  The only ways out are the side conditions at 0-mod-4 gaps, defects and the edges.
- `tokens/ngc.py` / `tokens/ngw.py` (worklist): token n-gram closures seeded with all 129,142 macro points between
  10^6 and 3·10^6 steps; lengths exact up to 4, else mod 4 (chain lengths k mod 2 with option `2`).
  2-grams: fail at once (spurious `D, g = 1` before a lone-1 chain). 3-grams and 4-grams: fail (a gap of 3 reaches
  S, i.e. a halt) through spurious shapes such as "even chain, gap 2, lone 1 chain" away from the tape end.
  Traces: `tokens/trace_g.py`, `tokens/trace_even.py`. Without the k-mod-2 option, 3-grams grew past 250k local
  configurations without failing or saturating.
- Real run (`tokens/k1.py`, `tokens/pat2.py`, `rounds/rfull.c`): "even chain, gap 2, lone 1" occurs only as the
  last two chains (0 of 193,558 macro points otherwise). Snapshots at 10^9 to 2·10^9 steps show the right side as
  a long fully generic interior (odd k, z = 2 mod 4) followed by a short **irregular tail** of 1 to 4 chains, e.g.
  `... 13_12 3.2 9.6 8$`, `... 15.2 2.2 9.6 8$`, `... 13_8 8$`, `... 15_0 7$`, `... 15.18 6$` (k.z, `_` marks a
  0-mod-4 gap, `$` the blank end). Irregular left blocks (0 mod 4) come from scans of that tail and can sit deep in
  L for a long time (section 9).
- So the invariant is not local in tokens: what is allowed near a token depends on its distance to the right end
  (tail) or on where an irregular block came from. Next: write down the tail grammar (last chains before `$`) and
  the life cycle of an irregular block (born from the tail, carried as 0-mod-4 block / even chain, consumed), then
  test an invariant of the form "generic tokens + tail grammar + at most a few marked irregular tokens with fixed
  context" with `tokens/inv2.py`-style random steps.

## 13. Which events can break parity, and the right-end tail (7 December, third session)

From the rules of section 11, by hand:
- c at S is always 1 or 2k - 1 (odd), so every block closed by S is even; g pushed by D is odd whenever it came
  from z - 3 (z even), b2 + 1 (b2 even) or 2k - 3 (defect consumption).
- So the **only** events that can create an odd gap or an odd block are: (1) S at a defect (k, 0) followed by a
  lone-1 chain (1, z2) with z2 not blank (the gaps merge: g = 2k - 4 + z2, even); (2) defects with k = 1 (they
  erase into L; created by D with g = 1 and c <= 2); (3) the left-end cases (L has fewer than 2 blocks).
- Lone-1 chains come from D-even with c = 2 (S at a lone-1 chain with z >= 4) or from S at a defect followed by a
  2-chain (k2 - 1 = 1); defects come from g = 1 at D (a 0-mod-4 gap run down to 4, or 2k - 3 = 1).

In the run (`rounds/tail.c`, `rounds/tailg.c` -> `rounds/tailg.txt`, 10^8 to 2·10^9 steps): the right side is a
generic interior (k odd >= 3, z = 2 mod 4: no defects, no lone 1s, no 0-mod-4 gaps) followed by a tail. The tail is
usually 1-3 chains (`e$`, `o$`, `o.F o$`, `o.F e$`, `e.T o$`, `o.0 o$`, ...; o/e = odd/even k > 4, T/F = gap 2/0
mod 4 > 4), but one irregular gap (0 or 0 mod 4) can sit up to ~12 generic chains before the end. The chain just
before the last one carries a 0-mod-4 gap that drops by 4 at each visit of the head (e.g. 9.16 6$ -> 9.12 6$ ->
9.8 6$ -> 9.4 6$): the right end is a counter.

Plan for the next session: a token-level CTL (abstract config = head data + inward-DFA states for L and R; a step
pops at most 2 tokens per side through DFA predecessors and pushes through DFA successors), with hand-made DFAs:
R inward from the blank end = tail grammar (from `tailg.txt`), then generic chains, with a bounded count of marked
irregular tokens and their one-neighbour conditions (k >= 2 next to a defect or 0-mod-4 gap, no lone 1 after a
defect unless it is the last chain); L = generic blocks (2 mod 4) with a bounded count of 0-mod-4 blocks and the
left-end staircase. n-gram closures cannot do this (they lose the distance to the blank end; section 12).

## 14. Token-level CTL with learned DFAs (8 December)

`tokens/tctl.py`: abstract config = (head, left DFA state, right DFA state). A step pops 2 tokens per side through
the DFA predecessors, applies the token rule, and pushes through the DFA, adding transitions as it goes (growing
closure, seeded with 129k real macro points). The DFA state is sigma(prefix), where sigma is an irregular-token
counter (total, or generic tokens since the last irregular one; cap 3) together with the last 1-2 tokens.
All four variants fail in the same way. A D-turn with g = 1 and c = 2 pushes a defect with k = 1, which leads to a
1-run of length 3. The spurious path runs through "S with c = 3 mod 4 at a chain with a 4-gap" after an even chain,
so it closes a 0-mod-4 block and then erases it. The real run never shows this. So the life cycle of irregular
tokens (born in the right-end tail, carried as 0-mod-4 blocks or even chains, used up by defects) must be followed
explicitly. Short histories or counters do not capture it. Next: trace individual irregular tokens in the real run,
from birth to death (`rounds/ev.py` gives the round-level events), and write their life cycle as a finite table.

## 15. Pointer (9 December)

The life-cycle table is done: see `../lifecycle/NOTES.md`. The irregular lengths are conserved Z/2 charges (one source:
the left end), and the parity law reduces to one race between charges and rare interior lone 1s (scars).
