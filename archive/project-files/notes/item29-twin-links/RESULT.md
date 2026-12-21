# Item 29 of brainstorm-50-dec14: "stack machine first for the Lean-only twin links" (14 Dec 2026)

**Result: nothing to submit. Both pairs named in the item are already settled as far as busycoq goes.**

1. `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` / `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` (G12 1a/1b)
   is **already upstream**: `SOC23Pairs.eqv_141 : halts tm_a c0 <-> halts tm_b c0` in
   `verify/Eqv_SOC23PairsShort.v` on ccz181078/busycoq BB6 (maintainer's commit 20f5933, 9 Dec; checked at BB6 head
   1db1e73 on 14 Dec). It is already the shared-counter-model form. The row "not submitted" in
   `notes/equivalences-not-in-busycoq.md` (8 Dec) is stale.

2. `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` / `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA` (Sierpinski / Pascal E twin)
   is **not an equivalence**. The Lean link (`lean/JointE.lean` of the 1RB0LF machine) is
   `halts_or_iff_break : (M halts ∨ P halts) ↔ ¬ NoBreak` and `neither_iff_noBreak`; at a break exactly one of the two
   halts (`D> 1`: P halts, M runs on; `D> 0 1`: M halts, P runs on). `NoBreakE.lean` gives "neither halts" only under
   the Pascal list hypothesis. So there is no `halts tm1 <-> halts tm2` to port, the same situation as the NoBreak
   "same run" pairs that were dropped on 9 Dec as "nothing to port". It is also the Pascal twin, which the brainstorm
   header lists as parked.

What would change this: a proof that a break never happens (that is the open non-halting question itself), or a
proof that the first break always halts both (false on the observed cases above).
