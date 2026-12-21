# Option 2: hand-made block model of local runs (thread "Prove local runs end with a hand-made model")

Code: `scratch/model/` (evf.py = event function F, evfit.py, rec.py, srtrace.py, st.py space-time printer).

## Event function
F(q, t, l, Y): tape `... 1 | 0 1^(t-1) [q> 1^l 0 1^Y0 0 1^Y1 ...]` (head on the first cell of R = 1^l 0 Y, the
token's last 1); run until the head moves left of the token's 0. After an exit the head sits on the previous
token's last 1, so events chain leftward in any state.

Local rules (checked on random Y, l <= 12; output (q', l', P) means R' = 1^l' 0 P ++ Y):
- A,1,l>=2 -> A,3,[l-2]      A,2,1 -> A,3,[0]      A,2,l>=2 -> C,4,[l-2]
- B,1,l>=6 -> D,3,[1,1,l-6]  B,2,l>=3 -> A,3,[1,l-3]
- C,1,l -> C,l+2             C,2,l -> E,l+3
- D,1,l -> E,l+2             D,2 -> HALT
- E,1,l -> C,2,[l-1]         E,2,l>=7 -> D,3,[1,1,1,l-7]
- F,* -> HALT
Nonlocal (read into Y): A,1,1; B,1,1..5; B,2,0..2; E,2,1..6.

## Top level reduces to one event
The window `(01)^4 B> 1 1 T` is F(B,2,2,T) followed by three t=1 events (the wall tokens). With the local rules,
C->C, D->E->C, E->C, F->halt, so **the local run exits in C or halts iff F(B,2,2,T) ends in C, D, E, F or halts**.
Measured over all T of <= 7 blocks of 0..5: outputs C4, D3, E5..E22, F10..F26, HALT; never A or B.

## Recursion
F(B,2,2,[Y0]+Y) = F(q', 2, l', Y') where (q', l', Y') = F(B,2,Y0,Y), for Y0 >= 1 (checked on 38,880 tails).
(8 glue steps move the head to `0 1 B> 1^Y0 0 Y` one token further right.) Next: the same for every nonlocal event,
then an invariant on output states, then termination by induction on the tail length.

## More recursions (recsearch.py; each checked on 60 random tails per Y0)
F(q,t,l,[Y0]+Y) = F(q', t2, l'+e, Y') with (q',l',Y') = F(q1,t1,Y0+d,Y):
- B,2,{1,2}: q1=B,t1=2,d=0, t2 = 1 resp. 2, e=0 (all Y0; Y0=0 uses the local B,2,0 -> exit C in 3 steps)
- B,1,2: q1=B,t1=2,d=0,t2=1 (Y0>=1)     B,1,4: q1=C,t1=2,d=0,t2=2,e=+1
- B,1,1: Y0=1: D,1,d=0,t2=2,e=-1; Y0>=2: C,2,d=-2,t2=2,e=0
No simple form for A,1,1, B,1,{3,5}, E,2,1..6.

## Decomposition into glue + nested events (decomp.py, decstat.py)
Every nonlocal event is: a few glue steps, then 1 to 3 maximal nested events (each an event F at a cell to the
right, so on a strictly shorter part of the tape), with glue in between. E.g.
- A,1,1 [Y0>=1]: 6 glue, nested F(B,2,Y0,Y[1:]) at cell 2, 1 glue.
- E,2,3: 4 glue, nested F(A,1,1,Y) at cell 4, then glue (sometimes more nested events).
- E,2,l for l=4..6: nested F(A,1,l-2,Y) at cell 4 (a local rule), then nested F(A,1,1,[1,l-4]+Y) at cell 2.
- B,1,{3,4,5}: 7 glue, nested F(A,1,1,[l-3]+Y) at cell 2.
So the model is: an accelerated block machine (local rules as macro steps, glue as literal steps) whose nested
calls are on strictly shorter tape. Termination then follows by induction on the number of cells from the
event's R start to the end of the tail (needs: glue never writes past the end by more than a constant; measured
<= 2 cells).
Plan: (1) write this accelerated model as code and check it equals the TM on all tails up to 8 blocks;
(2) the exit-state invariant: abstract interpretation on (state, l-class, Y' = pushed blocks ++ Y-suffix);
(3) Lean.

## The exact block model (model.py) and the exit-state invariant (absint.py)  — 9 Dec 2026, ~07:00 UTC
Model M(q,t,l,Y): the 11 local rules plus
- B,2,0,Y -> (C, 4+Y0, Y[1:])            (Y0 = 0 when Y is empty)
- B,2,l in {1,2} and B,1,2: chain_l(M(B,2,Y0,Y[1:]))   (chain_t(q,l,Y) = M(q,t,l,Y); t=1 for B,1,2)
- A,1,1 (Y0>=1): glueA(M(B,2,Y0,Y[1:])), glueA: C->(D,l+1) D->(F,l+1) E->(B,1,[l-1]+Y) A->(C,2,[l-2]+Y) if l>=2
  else (A,2,Y), F->HALT
- E,2,5: glueCD(M(A,1,1,[1,1]+Y)), glueCD: C->(D,l+1), D->(F,l+1)
Checks: M(B,2,2,T) == F(B,2,2,T) (the real machine) on every tail of <= 6 blocks of 0..5 (46,656) and 20,000 random
tails of up to 30 blocks with values up to 12; no other event kind is ever needed (no fallback on <= 7 blocks).
Reached nonlocal kinds: only A,1,1 / B,2,0 / B,2,1 / B,2,2 / E,2,5.

absint.py: abstract interpretation of M over (state, l class 1..>=7, first-block class 0..>=3 or unknown),
fixpoint in 16 iterations over 49 call kinds, no unhandled case. Result:
**M(B,2,2, any tail) ends in C, D, E, F or HALT, never A or B**, hence (by the wall rules C->C, D->E->C, E->C,
F->halt) every local run that ends exits in C or halts. This is the statement the automatic analysis could not get.

Still open:
- termination of M (rank.py): inner calls are on strictly shorter R; chain continuations get outputs that can be
  up to 2 cells longer (5 when the next step is terminal). Plan: size-change bounds in the abstract interpreter.
- reach bound (outputs never extend the content by more than a few cells; needed for the window in localEnd).
- Lean: each model rule is a parametric macro rule (local ones by symtm-style lemmas; the recursive ones split
  into glue lemmas plus a nested event); then M as a well-founded function and the invariant as an inductive lemma.

## Termination of M: where it stands (ext.py, rank.py)
- Inner calls: B,2,l -> B,2,Y0 on Y[1:] (size s-l-1); A,1,1 -> B,2,Y0 on Y[1:] (size s-Y0-2... strictly smaller);
  E,2,5 -> A,1,1 on [1,1]+Y (same size, so rank E,2,5 above A,1,1) -> B,2,1 on [1]+Y (size s-3).
- Chain continuations: chain arg size = s - l + e_inner for B,2,l, where e = growth of the content end
  (size(out) - (t+1) - size(in)). Measured e per kind (30,000 random tails): local rules 0 or -1; B,2,0 <= 1;
  A,1,1, B,2,1, E,2,* <= 2; B,2,2 <= 4. Chains into a nonlocal kind only happen as B,2,2 -chain2-> E,2,5.
- Naive per-kind bounds do not compose (B,2,2 = inner B,2 (e<=4) + E,2,5 (e<=2) would allow 6; measured max 4),
  because content only grows when an event reaches the blank end. Next: add an "at end" class (Y empty) to the
  abstract domain, carry e bounds through absint, and use measure (size to a fixed end bound, kind rank).
  Equivalent route: prove the global reach bound (content end never moves more than 4 past the original end),
  then the measure (E* - R start, kind rank) handles everything except B,2,1's chain1, whose continuations
  are always local rules (B,2 outputs never start a nonlocal t=1 event; to double-check in absint).
- absint fixed (get registers keys); same result. Reachable nonlocal keys: B,2,{0,1,2} (as inner calls only) and
  E,2,5 (only as a chain2 continuation). E,2,5(Y) = glueCD(glueA(chain1(B,2,1(Y)))), so recursion:
  B,2,l(s) -> B,2,Y0 (s-l-1) [+ chain_l, local or E,2,5]; E,2,5 arg size = s + e_inner - 2 ... -> B,2,1 of size
  s + e_inner - 4. Measured: when the inner output is (E,5,..), e_inner <= 2, so sizes drop by >= 2.
  Next step: absint with Y classes {end,0,1,2,>=3} and an e (content-end growth) component, to prove
  e <= 2 on every path into E,2,5 and e <= 4 overall (that also gives the reach bound for localEnd's window).

## Termination of the model: closed (absint2.py), 9 Dec 2026 ~06:40 UTC
e = growth of the content end of a call = size(out) - (t+1) - size(in), size(l,Y) = l + sum(Yi+1).
Exact e algebra: every local rule has e = 0 (or -1 when a pushed 0 is trimmed at the end); B,2,0 on an empty tail
has e = 1, else 0; B,2,l (l=1,2): e = e(inner) + e(chain) (+1 when Y is empty); A,1,1, glueA, glueCD, E,2,5 add
nothing. absint2.py carries max e through the abstract fixpoint (yc classes Empty,0,1,2,>=3), 18 iterations, 50
keys, no unhandled case, and its bounds equal the measured maxima: e(B,2,2) <= 4, e(B,2,1) <= 2, and every output
(E,5,..) has e <= 2.
Measure: mu(B,2,l call of size s) = (s, 2); mu(E,2,5 call of size m) = (m-3, 3). Recursive edges:
- B,2,l(s) -> inner B,2,Y0 of size s-l-1                       (strictly smaller s)
- B,2,2(s) -chain2-> E,2,5 of size s + e1, e1 <= 2 -> mu (s+e1-3, 3) <= (s-1, 3) < (s, 2)
- E,2,5(m) -> B,2,1 of size m-4                                 -> (m-4, 2) < (m-3, 3)
- every other chain continuation is a local rule (checked in the table).
So by strong induction on mu, with the abstract table as the inductive invariant, every call ends, its output is
in the table, and its content end grows by at most 4 (reach-type bound for the top call: <= 4 cells).
Step bound: each call does O(l + 1) own steps and has at most 2 nonlocal children, depth <= 2s, so an
exponential bound (for example 2^(3n+20) for a tail of n cells) is immediate; the measured growth is linear
(about 14 steps per cell), but a linear proof would need amortization.
Lean plan: (1) each model rule as a parametric TM lemma (11 local rules, B,2,0, the glue for B,2,{1,2},
A,1,1, E,2,5); (2) the abstract table as a Prop on outputs; (3) one strong induction on mu giving: the run from
an event start reaches an exit configuration with output in the table within fuel(size) steps.

## Lean: done (9 Dec 2026 ~06:40 UTC)
Files: scratch/model/lean/ (ModelRules.lean via gen_rules.py = repo lean/modelrules.py, ModelRun.lean, MapG.lean).
- The Lean model `ev fuel q t l Y` inlines E,2,5 as glue(glue(chain1(ev B 2 1 Y))) (glue = gC/gD/gE/gA2/gA1/F),
  so its inner call has size m-4. B,2,{1,2} use hd Y (empty tail reads as an empty block, enc [] = cons false blank).
- No abstract table needed in Lean: three hand-stated output predicates suffice (Y is irrelevant to the kinds):
  O1 (B,2,l, l != 2): halt | A3 (sz<=s+3) | C(2 or >=4) (sz<=s+5) | E5 (sz<=s+5);
  O2 (B,2,2): halt | C(2 or >=4) | D3 | E(5 or >=7) (all sz<=s+5) | F (sz<=s+7);  OE (E,2,5): halt | D3 (<=m+3) | F (<=m+5).
  Empty tails are computed directly (B,2,1,[] -> C6, B,2,2,[] -> E7).
- Measure as fuel: B,2,1: 4*sz+2, B,2,2: 4*sz+4, E,2,5: 4*(1+ysz Y)+3.  ev_total by plain induction on fuel.
- localEnd in MapG now = wall1^3 (ev (4*(2+ysz T)+4) B 2 2 T); halts_iff has no hf. #eval agrees with py/phig.py
  on 3000 random (M, tail) pairs (up to trailing empty blocks).
- Patch: merge-train/incoming/localrun-ends-unconditional.patch.
