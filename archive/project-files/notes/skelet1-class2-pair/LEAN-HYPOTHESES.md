# The Lean halt theorem for 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---, and what it still assumes

Thread "Formalize the Skelet 1-like halt proof", 8 Dec 2026. Files: `lean/Abs.lean`, `AStep.lean`, `ASound.lean`,
`ARun.lean`, `Final.lean` in the holdout directory.

## The theorem

```lean
theorem halts_of_hidHyp {Inv : Nat → List It → Nat → Nat → Prop} {Post : Nat → List (Nat × Nat) → Nat → Nat → Prop}
    (hh : HidHyp (2 ^ 28) visAt Inv Post) (h0 : Inv 0 (its5000.drop 36) a5000 b5000) : TM.Halts trans init
```

`visAt n` (Final.lean) is the abstract visible part at event n, counted from checkpoint 5000:
`(avrun (2^28) n vis0).getD []` for n ≤ 4,468,397, and `vis3` (after the WM-to-zero event) at 4,468,398.
`Inv` and `Post` are indexed by the event number. They may use anything computed from `visAt`, such as
R_n = Σ_{m≥n} nextK_m or the type of the previous special sweep (wall vs O-M/O-Z).

What is machine-checked:

1. Blank tape to checkpoint 5000 (`reach5000`).
2. The abstract visible run from the first 36 items of checkpoint 5000 (`avrun (2^28) 4468397 vis0 = some visF`, by
   `native_decide`). Values are exact or "at least n". The visitor item gets v = "at least 2^28".
3. Every abstract event is sound (`avstep_sim`): arrivals (`nextKA_sound`, `ffA`, `ffOKA`), the special sweep (every
   rule, `step0A_sound`), the visitor, `normalize` (`normA_sound`) and the cut (`cutA_sound`).
4. The last two events by hand: `r_wmz` (M below d1(1,0) becomes I), then `r_haltI` (the halt on I).

The configuration is always `Kc (V ++ H) a b`: V is the visible items (described by `visAt n`), H is the hidden
items below them.

## The hypotheses (`HidHyp bound visAt Inv Post` in ARun.lean)

`Inv` and `Post` are any predicates. `Inv n H a b` holds before event n. `Post n osH a1 b1` holds just before event n's special
sweep that reaches the visible part, when the hidden part is the passed digits `osH` (least significant first; `pd
(x, y) = d1(x+2, y+1)`).

- **deliver** (event n): for all `H a b top ds` with `Inv n H a b`, `hasIL (top ++ seg ds) (visAt n)` (the visible
  part is the one of event n) and `ffOK ds (nextK ds)`, there are `osH a1 b1` with `Post n osH a1 b1` and
  `Reach (Kc (top ++ seg ds ++ H) a b) (Kc (top ++ seg (ff ds (nextK ds)) ++ (osH.map pd).reverse) (a1+1) (b1+1))`.
  In words: the hidden part delivers exactly `nextK ds` plain carries to the visible bottom digits `ds`, with deep
  events in between, and then is all passable when the special sweep comes. This is the deep fuel (D_A).
- **carry**: `Post n osH a1 b1 → Inv (n+1) (osH.map cd).reverse (a1+2) (b1+3)`, with `cd (x, y) = d0(x+2, y)`.
- **over**: `Post n osH a1 b1 → m ≤ tc → Inv (n+1) ((bsh tc osH).1 ++ [d1((bsh tc osH).2 + 1, a1+1)]) (b1+4) 1`.
  This is used when the leftover value is abstract (at least m).
- **visitor**: `Post n osH a1 b1 →` the hidden part after an overflow with exact leftover `tc` is
  `d0(tc, v0) :: H0` with `2^28 ≤ v0` and `Inv (n+1) H0 (b1+4) 1`. The top digit becomes visible.
- **merge** (any n): `Inv n H a b →` for every u there are `H' a'` with `Inv n H' a' b` and
  `Kc (l ++ d1(u,0) :: H) a b = Kc (l ++ H') a' b` for all l. This is normalize merging the last visible item into
  the hidden top.
- **cut** (any n): `Inv n H a b → hasIL X Xa → cutA Xa = [] → Inv n (X ++ H) a b`. This is the visible tail, from the first item
  with two abstract values, joining the hidden part.
- **h0**: `Inv 0 (its5000.drop 36) a5000 b5000`. The cut item c (index 36) is the top hidden item.

The bound is 2^28, as the math thread asked. 2^33 is not used. The abstract nextK is order-independent: the minimum
of the exact candidates, with every abstract candidate's bound required to be at least that minimum.

deliver is needed only for the visible part of event n, so `Inv` can carry a finite fuel budget tied to R_n.
Merge and cut happen after event n's sweep and keep the index n+1.
