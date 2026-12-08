import Park

/-!
# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: bounces, split at the cursor

A bounce is a left half (B at the right end to D at the cursor, `left_half_gen`), what happens at the cursor (an
*action*), and a right half (`right_half` when the counter is positive, `right_half_zero` + `restart` when it is 0:
a park).  An action takes the swept words right of the cursor (`sw`) and the words left of it, and leaves a new
partial: `x^k` after the base `0 1` (partial k), or `x^k` after `0 1 0 1 1 1` (partial -1 with the digit k + 2
emitted first).  `bounce_of_act` and `park_of_act` turn any action into a bounce or a park; the actions proved here
are the cursor eating x or z (either partial), and the cursor meeting an old cursor: a park P with x^r and a z
left of it (partial p becomes p + r + 5), or a park Pm with the partial -1 (p becomes p + 4).
-/

namespace H140963

open TM

/-- The words right of the cursor after the left sweep, without the counter. -/
def sw : Part → List Nat → Tape → Tape
  | .pos p, bs, R => swR (p :: bs) R
  | .neg, as, R => cons true (cons true (cons false (cons false (swR as R))))

theorem left_half_gen (q : Part) (bs : List Nat) (C : Nat) (T : Tape) :
    Reach (cfgS q bs C T) ⟨T, cons false (sw q bs (cnt C)), .D⟩ := by
  cases q with
  | pos p => exact left_half_any (p :: bs) C T
  | neg => exact (left_half_any bs C (m1 T)).trans (reach_of (b_ml T (swR bs (cnt C))))

/-- Where the new partial starts: `0 1` (partial k), or `0 1 0 1 1 1` (partial -1, digit k + 2 emitted). -/
def base : Bool → Tape → Tape
  | false, T => T
  | true, T => m1 T

/-- The configuration after a bounce: partial k (nb = false) or partial -1 and digits k :: bs (nb = true). -/
def res (nb : Bool) (k : Nat) (bs : List Nat) (C : Nat) (T : Tape) : Config :=
  ⟨dng (rep C xr (blocksL bs (zL (rep k xr (base nb T))))), blank, .B⟩

theorem res_pos (k : Nat) (bs : List Nat) (C : Nat) (T : Tape) : res false k bs C T = posCfg k bs C T := rfl
theorem res_neg (k : Nat) (bs : List Nat) (C : Nat) (T : Tape) : res true k bs C T = negCfg (k :: bs) C T := rfl

/-- An action at the cursor: from D right of the cursor (words `Tin` left of it, partial q with digits bs) to B
right of the new partial (`x^k` on `base nb (0 1 L)`), the digits bs' still to be written back. -/
def Act (Tin : Tape) (q : Part) (bs : List Nat) (nb : Bool) (k : Nat) (bs' : List Nat) (L : Tape) : Prop :=
  ∀ R, Reach ⟨Tin, cons false (sw q bs R), .D⟩ ⟨dng (rep k xr (base nb (dng L))), swR bs' R, .B⟩

theorem bounce_of_act {Tin : Tape} {q : Part} {bs : List Nat} {nb : Bool} {k : Nat} {bs' : List Nat} {L : Tape}
    (h : Act Tin q bs nb k bs' L) (C : Nat) : Reach (cfgS q bs (C + 1) Tin) (res nb k bs' C (dng L)) :=
  (left_half_gen q bs (C + 1) Tin).trans ((h _).trans (right_half bs' C _))

theorem park_of_act {Tin : Tape} {q : Part} {bs : List Nat} {nb : Bool} {k : Nat} {bs'' : List Nat} {b : Nat}
    {L : Tape} (h : Act Tin q bs nb k (bs'' ++ [b]) L) :
    Reach (cfgS q bs 0 Tin) (negCfg [] (2 * b + 3) (dng (pushZX bs'' (rep k xr (base nb (dng L)))))) :=
  (left_half_gen q bs 0 Tin).trans ((h _).trans ((right_half_zero _ _).trans (restart bs'' b _)))

theorem act_px (p : Nat) (bs : List Nat) (L : Tape) : Act (dng (app xr L)) (.pos p) bs false (p + 3) bs L := by
  intro R
  have h1 := reach_of (b_curx L (swR (p :: bs) R))
  have h2 := reach_of (b_ap p (app xr (dng L)) (swR bs R))
  rw [ap_out] at h2
  exact h1.trans h2

theorem act_pz (p : Nat) (bs : List Nat) (L : Tape) : Act (dng (zL L)) (.pos p) bs true (p + 3) bs L := by
  intro R
  have h1 := reach_of (b_curz L (swR (p :: bs) R))
  have h2 := reach_of (b_ap p (app xr (m1 (dng L))) (swR bs R))
  rw [ap_out] at h2
  exact h1.trans h2

theorem act_mx (as : List Nat) (L : Tape) : Act (dng (app xr L)) .neg as false 2 as L := by
  intro R
  exact (reach_of (b_curx L _)).trans (reach_of (b_am (app xr (dng L)) (swR as R)))

theorem act_mz (as : List Nat) (L : Tape) : Act (dng (zL L)) .neg as true 2 as L := by
  intro R
  exact (reach_of (b_curz L _)).trans (reach_of (b_am (app xr (m1 (dng L))) (swR as R)))

theorem rep_xx (a b : Nat) (T : Tape) : rep a xr (rep b xr T) = rep (a + b) xr T := (rep_add a b xr T).symm

/-- The cursor meets a park P: the old cursor `0 1`, and left of it x^r and a z (what remained of the digit the old
cursor was eating).  One bounce eats all of it: the partial p becomes p + r + 5. -/
theorem act_P (p r : Nat) (bs : List Nat) (L : Tape) :
    Act (dng (dng (rep r xr (zL L)))) (.pos p) bs false (p + r + 5) bs L := by
  intro R
  have h1 := reach_of (b_curP r L (swR (p :: bs) R))
  have h2 := reach_of (b_ap p (app xr (rep r xr (app xr (app xr (dng L))))) (swR bs R))
  rw [ap_out] at h2
  refine h1.trans (reach_eq h2 ?_)
  rw [rep_app_comm, rep_app_comm, rep_xx]
  congr 3; omega

/-- The cursor meets a park Pm: the old cursor `0 1` with the partial -1 `0 1 1 1` right of it.  The partial p
becomes p + 4. -/
theorem act_Pm (p : Nat) (bs : List Nat) (L : Tape) : Act (dng (m1 (dng L))) (.pos p) bs false (p + 4) bs L := by
  intro R
  have h1 := reach_of (b_curPm L (swR (p :: bs) R))
  have h2 := reach_of (b_ap p (app xr (app xr (dng L))) (swR bs R))
  rw [ap_out] at h2
  refine h1.trans (reach_eq h2 ?_)
  rw [rep_app_comm]; rfl

end H140963
