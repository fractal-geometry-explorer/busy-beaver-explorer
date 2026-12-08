import Steps

/-!
# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: a park meeting an older park

When the cursor (partial p) eats its way to a park P (old cursor `0 1`, x^r left of it) and right under the x^r lies
an older park P2 (another `0 1`, x^r₂ left of it), D does not stop: it passes both old cursors (`b_pass`), which
look to it like x^(r+2), and sweeps on to the left.  Right of the cursor it now sees one block of
r₂ + r + 2 + p x's: the digit r₂ + r + p + 4 of `py/reset_sim.py`.  Where D stops decides what happens next:

* a third park right under x^r₂ (P-on-P-on-P): D is at that park's cursor, so the bounce goes on as an action there
  with partial r₂ + r + 2 + p (`act_PPP`);
* a z under x^r₂, then raw blocks down to an older park P3 with its store x^b (P-on-P, resume at P3): an action at
  P3 with partial b and the raw blocks put first (`act_PP_P`);
* the same down to a park Pm with the partial -1 (resume at Pm): an action at Pm with the partial -1 (`act_PP_Pm`);
* the same down to the left end (P-on-P at the end): the tape is the next visit (`bounce_PP_end`).
-/

namespace H140963

open TM

theorem swR_append : ∀ (cs ds : List Nat) (R : Tape), swR (cs ++ ds) R = swR cs (swR ds R)
  | [], _, _ => rfl
  | c :: cs, ds, R => by simp only [List.cons_append, swR, swR_append cs ds R]

/-- The two old cursors and the x^r between them, as D sees them: x^(r+2). -/
theorem pass_out (r : Nat) (R : Tape) :
    cons true (cons true (cons false (cons true (rep r [true, false, true] (cons true (cons false R))))))
      = rep (r + 2) xr R := by
  rw [rot101]
  show app xr (rep r xr (app xr R)) = _
  rw [rep_app_comm]; rfl

/-- D passes the cursor, the park P, x^r, the park P2, x^r₂ and the blocks `cs` under it (each block x^c z). -/
theorem pass_PP (p r r2 : Nat) (cs bs : List Nat) (T R : Tape) :
    Reach ⟨dng (dng (rep r xr (dng (rep r2 xr (blocksL cs T))))), cons false (sw (.pos p) bs R), .D⟩
      ⟨T, cons false (swR (cs ++ (r2 + r + 2 + p) :: bs) R), .D⟩ := by
  have h1 := reach_of (b_pass r (rep r2 xr (blocksL cs T)) (sw (.pos p) bs R))
  rw [pass_out] at h1
  have h2 := reach_of (b_xl r2 (blocksL cs T) (rep (r + 2) xr (sw (.pos p) bs R)))
  have h3 := bsweep_left cs T (rep r2 xr (rep (r + 2) xr (sw (.pos p) bs R)))
  refine reach_eq (h1.trans (h2.trans h3)) ?_
  rw [swR_append]
  show (⟨T, cons false (swR cs (rep r2 xr (rep (r + 2) xr (rep p xr (zR (swR bs R)))))), .D⟩ : Config) = _
  rw [rep_xx, rep_xx]; rfl

/-- **P-on-P-on-P**: a third park right under x^r₂.  The bounce goes on at its cursor with partial
r₂ + r + 2 + p; this bounce is the only one counted. -/
theorem act_PPP {p r r2 : Nat} {bs : List Nat} {Tin : Tape} {nb : Bool} {k : Nat} {bs' : List Nat} {L : Tape}
    (h : Act Tin (.pos (r2 + r + 2 + p)) bs nb k bs' L) :
    Act (dng (dng (rep r xr (dng (rep r2 xr Tin))))) (.pos p) bs nb k bs' L := fun R =>
  (pass_PP p r r2 [] bs Tin R).trans (h R)

/-- **P-on-P, resume at a park P3**: a z under x^r₂ and the raw blocks `cs` down to P3 with its store x^b.  The
bounce goes on at P3 with partial b; the raw blocks and the new digit r₂ + r + p + 4 come first. -/
theorem act_PP_P {p r r2 b : Nat} {cs bs : List Nat} {Y : Tape} {nb : Bool} {k : Nat} {bs' : List Nat} {L : Tape}
    (h : Act (dng Y) (.pos b) (cs ++ (r2 + r + 2 + p) :: bs) nb k bs' L) :
    Act (dng (dng (rep r xr (dng (rep r2 xr (blocksL (b :: cs) (dng Y))))))) (.pos p) bs nb k bs' L := fun R =>
  (pass_PP p r r2 (b :: cs) bs (dng Y) R).trans (h R)

/-- **P-on-P, resume at a park Pm** (partial -1, `0 1 0 1 1 1`): the bounce goes on at Pm with the partial -1. -/
theorem act_PP_Pm {p r r2 : Nat} {cs bs : List Nat} {Y : Tape} {nb : Bool} {k : Nat} {bs' : List Nat} {L : Tape}
    (h : Act (dng Y) .neg (cs ++ (r2 + r + 2 + p) :: bs) nb k bs' L) :
    Act (dng (dng (rep r xr (dng (rep r2 xr (blocksL cs (m1 (dng Y)))))))) (.pos p) bs nb k bs' L := fun R =>
  (pass_PP p r r2 cs bs (m1 (dng Y)) R).trans ((reach_of (b_ml (dng Y) _)).trans (h R))

/-- **P-on-P at the left end**: the raw blocks reach the leading z (the block x^0 z on the blank).  D stands at the
left end and the tape is the next visit: the raw digits, the new digit r₂ + r + p + 4, the digits right of the
cursor, and the counter. -/
theorem bounce_PP_end (p r r2 : Nat) (cs bs : List Nat) (C : Nat) :
    Reach (cfgS (.pos p) bs C (dng (dng (rep r xr (dng (rep r2 xr (blocksL (0 :: cs) blank)))))))
      (visit ((cs ++ (r2 + r + 2 + p) :: bs).map (· + 1) ++ [C])) := by
  have h1 := left_half_gen (.pos p) bs C (dng (dng (rep r xr (dng (rep r2 xr (blocksL (0 :: cs) blank))))))
  have h2 := pass_PP p r r2 (0 :: cs) bs blank (cnt C)
  refine reach_eq (h1.trans h2) ?_
  show (⟨blank, _, .D⟩ : Config) = ⟨blank, _, .D⟩
  rw [← digs_swR]; rfl

end H140963
