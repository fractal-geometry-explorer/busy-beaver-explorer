import Tokens
import TM.DigitWord

/-!
# Long runs of 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA by its digits

The token rules of `Tokens.lean` contain the rules of `TM/DigitWord.lean`, so the proved program there runs this machine.
Here are the rules it does not know: a missing block or a block 0 at an A frame, and the gaps 1 and 2 at an E frame.
Hand-written.
-/

namespace H5088

open TM

def frame : DW.Fr → Fr
  | .a L p R => .a L p R
  | .e L k R => .e L k R

/-- The machine runs from `f` to `g` in at least `n` steps. -/
def Reaches (n : Nat) (f g : DW.Fr) : Prop := ∃ t, n ≤ t ∧ steps t (frame f).cfg = some (frame g).cfg

theorem Reaches.of_step {f g : DW.Fr} {n m : Nat} (h : mstep (frame f) = some (frame g, n)) (hm : m ≤ n + 1) : Reaches m f g :=
  ⟨n + 1, hm, mstep_sound h⟩

open DW in
/-- One rule that does not look behind the gaps of the frame. -/
def loc : RFr → Option RFr
  | .a L 0 R =>
    match pop R with
    | none => some (.e L 4 [])
    | some (0, R) =>
      let u := pop0 R
      let v := pop0 u.2
      match u.1 with
      | 0 => some (.e L (4 + v.1) v.2)
      | b + 1 => some (.a (push b 1 L) (3 + v.1) v.2)
    | some (1, R) => let u := pop0 R; some (.e L (4 + u.1) u.2)
    | some (b + 2, R) => let u := pop0 R; some (.a (push b 1 L) (3 + u.1) u.2)
  | .a _ (_ + 1) _ => none
  | .e L k R =>
    match pop L with
    | none => none
    | some (0, L) =>
      match pop L with
      | none => none
      | some (0, L) => some (.e L 1 (push k 1 R))
      | some (g + 1, L) => some (.a (push g 1 L) 0 (push k 1 R))
    | some (1, L) =>
      match pop L with
      | some (0, L) => some (.a (push 0 1 L) (k + 1) R)
      | _ => none
    | some (2, L) => some (.e L 2 (push k 1 R))
    | some (g + 3, L) => some (.a (push g 1 L) 1 (push k 1 R))

open DW in
/-- The rules beyond the last gap. -/
def fin : RFr → Option RFr
  | .e [] k R => some (.a [] 1 (push k 1 R))
  | .e [(0, 1)] k R => some (.a [] 0 (push k 1 R))
  | _ => none

theorem hd_eq (R : List Nat) : DW.hd R = hd R := by cases R <;> rfl

open DW in
theorem loc_ok {f g : RFr} (h : loc f = some g) (X : List Nat) : Reaches 0 (f.on X) (g.on X) := by
  unfold loc at h
  split at h
  · next L R =>
    split at h
    · next hR => cases h; rw [RFr.on, pop_none hR]; exact .of_step (n := 12) rfl (by omega)
    · next s hR =>
      have h1 := pop0_spec s
      have h2 := pop0_spec (pop0 s).2
      rw [hd_eq] at h1 h2
      dsimp only at h
      rw [RFr.on, pop_some hR]
      split at h
      · next hb =>
        cases h
        refine .of_step (n := 12) ?_ (by omega)
        simp only [mstep, frame, h1.1, hb, h1.2, h2.1, h2.2, RFr.on]
      · next b hb =>
        cases h
        refine .of_step (n := b + 12) ?_ (by omega)
        simp only [mstep, frame, h1.1, hb, h1.2, h2.1, h2.2, RFr.on, ex_push1, List.cons_append]
    · next s hR =>
      cases h
      have h1 := pop0_spec s
      rw [hd_eq] at h1
      rw [RFr.on, pop_some hR]
      refine .of_step (n := 8) ?_ (by omega)
      simp only [mstep, frame, h1.1, h1.2, RFr.on]
    · next b s hR =>
      cases h
      have h1 := pop0_spec s
      rw [hd_eq] at h1
      rw [RFr.on, pop_some hR]
      refine .of_step (n := b + 8) ?_ (by omega)
      simp only [mstep, frame, h1.1, h1.2, RFr.on, ex_push1, List.cons_append]
  · cases h
  · split at h
    · cases h
    · next hL =>
      rw [RFr.on, pop_some hL]
      split at h
      · cases h
      · next hs => cases h; rw [pop_some hs]; simp only [RFr.on, ex_push1]; exact .of_step (n := 1) rfl (by omega)
      · next hs => cases h; rw [pop_some hs]; simp only [RFr.on, ex_push1]; exact .of_step (n := 0) rfl (by omega)
    · next hL =>
      rw [RFr.on, pop_some hL]
      split at h
      · next hs => cases h; rw [pop_some hs]; simp only [RFr.on, ex_push1]; exact .of_step (n := 4) rfl (by omega)
      · cases h
    · next hL => cases h; simp only [RFr.on, pop_some hL, ex_push1]; exact .of_step (n := 2) rfl (by omega)
    · next hL => cases h; simp only [RFr.on, pop_some hL, ex_push1]; exact .of_step (n := 1) rfl (by omega)

instance : DW.Rules where
  Rch := Reaches
  refl f := ⟨0, Nat.le_refl 0, rfl⟩
  trans := fun ⟨s, hs, h1⟩ ⟨t, ht, h2⟩ => ⟨s + t, by omega, steps_seq _ h1 h2⟩
  mono := fun ⟨t, ht, h⟩ hb => ⟨t, Nat.le_trans hb ht, h⟩
  fill1 _ _ _ := .of_step (n := 2) rfl (by omega)
  a1 _ R := .of_step (n := 8) (by rw [hd_eq]; rfl) (by omega)
  a2 _ b R := .of_step (n := b + 8) (by rw [hd_eq]; rfl) (by omega)
  e00 _ _ _ := .of_step (n := 1) rfl (by omega)
  e0 _ _ _ _ := .of_step (n := 0) rfl (by omega)
  e3 _ _ _ _ := .of_step (n := 1) rfl (by omega)
  e_nil _ _ := .of_step (n := 1) rfl (by omega)
  e0_nil _ _ := .of_step (n := 0) rfl (by omega)
  loc := loc
  loc_ok := loc_ok
  fin := fin
  fin_ok := by
    intro f g h
    unfold fin at h
    split at h
    · cases h; simp only [DW.RFr.on, DW.ex_push1]; exact .of_step (n := 1) rfl (by omega)
    · cases h; simp only [DW.RFr.on, DW.ex_push1]; exact .of_step (n := 0) rfl (by omega)
    · cases h

/-- `k` laps of the program from blank tape. -/
theorem runs_of_reaches {k T : Nat} (h : DW.reaches (.a [] 0 []) k T = true) : ∃ c, steps (2 ^ T) init = some c := by
  obtain ⟨g, t, h1, h2⟩ := DW.reach_of_reaches h
  have h3 : (frame ((DW.RFr.a [] 0 []).on [])).cfg = init := f0_cfg
  rw [h3, show t = 2 ^ T + (t - 2 ^ T) by omega] at h2
  exact steps_le trans h2


theorem runs_kernel2 : ∃ c, steps (2 ^ 233) init = some c :=
  runs_of_reaches (k := 14) (T := 233) (by decide +kernel)

end H5088
