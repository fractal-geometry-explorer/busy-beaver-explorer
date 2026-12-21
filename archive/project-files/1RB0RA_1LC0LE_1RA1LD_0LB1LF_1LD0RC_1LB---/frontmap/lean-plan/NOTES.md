# Lean plan for the carry counter (started 4 Dec 2026, after PR 807 merged)

Scripts here: trace.py/t2-t4.py (concrete traces), sx.py (symtm explore: run until a context is touched),
lpass.py / lpass2.py (automatic left-pass signal closure; lpass2 blows up on a = 0 levels, needs level-aware splitting).

## Found so far (symtm, all values, contexts L and R untouched)
Phase structure of a carry: ONE right pass in state A over every level with b in {0,1}, then a tick at the first
level with b >= 2, then a LEFT pass back that fixes each level (absorbs() is computed right-to-left on this pass).
- Right pass, level (a+1, 0):  `L A> (110)^a+1 11 R`      -> `L 0 (001)^a 0 0 1 0 A> R`         (Z0 form)
- Right pass, level (a+1, 1):  `L A> (110)^a+1 11 100 R`  -> `L 1 0 (010)^a 0 1 0 0 1 0 A> R`   (Z1 form)
- Right pass, a = 0:  `A> 11` -> `0 0 A>`;  `A> 11 100` -> `1 0 0 1 0 A>`
- Tick: `L A> (110)^a+1 11 (100)^b+2 R` -> `L C> 1 1 0 1 1 (011)^a 0 1 1 0 1 1 (100)^b R`  (= (a+3, b), head then
  steps left in D);  a = 0: `A> 11 100 100` -> `C> 11011011`.
- Left pass crossing a Z level (head on first cell of the right level, about to step left), e.g.
  `L Z0(a) C> 11011 R` -> `L B> 0 0 1 0 (010)^a+1 0 11011 R`; `L Z1(a) C> 11011 R` -> `L B> 10100 (100)^a+1 1 0 0 11011 R`.
  Signals seen: (C, tick start), (B, ...), finite for a >= 1 levels (lpass.py closes with ~8 signals) except one
  NeedSplit = the borrow case, where the head runs right across the whole right level: needs a 2-level window.
## Next
1. Level-aware splitting in lpass (track each level's token span; lengths change, so use the run's own tokens).
2. 2-level window for the borrow case; Q forms; front boundary (L1 meets the front) = the existing r2b0-type ends.
3. Then Lean: generate each signal lemma with bbtools.symtm.prove, and an induction over the level list.

## 4 Dec, later: generic left-pass closure does not close
lpass4.py (signals = changed tokens of the last W levels, any Z0/Z1/Z0e/Z1e level added on the left) reaches
200+ signals for W = 2 and W = 3, with failures where the head starts a NEW right pass (A>) after a borrow: the
borrowed-from level is rewritten whole ((c,d) -> (0,c+d) etc.), so a 1- or 2-level window cannot capture it.
Better plan: follow the rule's own case split (`carry.py`): for each case (tick; reset b=0 next absorbs / not;
b=1 next absorbs; borrow with the three outcomes) prove one symtm lemma on a window of 2-3 SYMBOLIC levels, with
the rest of the tape as contexts, and define the left-pass signal state as a function of absorbs(j+1) (seen in
traces: return state C after a Z0 level, E after a Z1 level, D when absorbed). Then induct over the level list in
Lean. Concrete traces: t4.py "[(9,0),(15,0),(9,1),(7,5)]" 2 150 (plain), "[(9,0),(9,1),(8,0),(7,5)]" (borrow).
