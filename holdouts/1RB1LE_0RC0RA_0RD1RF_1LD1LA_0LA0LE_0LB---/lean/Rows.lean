import Words
import RowLaw

/-!
# Rows of counters inside the machine 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---

Written by hand.  Away from the irregular places the elements of `Words.lean` are counters `ctr k`, and the word is made of the letters
`G = 1 0 1 0 1 0 1 1` and `Z = 0 0 0 0`.  `rows_ok`: a row of them reads letters exactly as `RowLaw.row` says, so the polynomial law
`RowLaw.law` holds for the machine.
-/

namespace H103399

open TM

/-- The counter that stands at `k`, one bit into its next letter. -/
def ctr (k : Nat) : X := ⟨.F (3 * k), -2 - 2 * k, [true], false⟩

def bits : Bool → List Bool
  | true => [true, false, true, false, true, false, true, true]
  | false => [false, false, false, false]

theorem fits_ctr {k m z : Nat} : Fits (ctr k) m z ↔ z = m + 2 * k := by
  simp only [Fits, ctr]; constructor
  · intro h; have := h.1; omega
  · intro h; exact ⟨by omega, by simp⟩

theorem ctr_G {k : Nat} {R W : Tape} (h : XOut (ctr (k + 1)) R W) : XOut (ctr k) (app (bits true) R) (app (bits false) W) := by
  intro m z f
  obtain rfl := fits_ctr.1 f
  have k1 := h (m + 2) (m + 2 * k + 4) (fits_ctr.2 (by omega))
  rw [rep_add] at k1
  have g1 := go_F11 (3 * k) m (app [false, true, false, true, false, true, true] R)
  have g2 := go_F10 (3 * k) (m + 1) (app [true, false, true, false, true, true] R)
  have g3 := go_F10 (3 * k + 1) (m + 1) (app [true, false, true, true] R)
  have g4 := go_F10 (3 * k + 2) (m + 1) (app [true, true] R)
  have g5 := go_F11 (3 * k + 3) (m + 1) R
  exact ((((g1.trans g2).trans g3).trans g4).trans g5).out k1

/-- The counter `k` after `1 0` reads `0 0 0`: it leaves `k` fresh counters. -/
theorem zero_out (k : Nat) : ∀ (m : Nat) (R W : Tape), COut (List.replicate k (ctr 0)) R W →
    Out false (.F (3 * k + 1)) m (app [false, false, false] R) (rep (m + 2 * k) [false] (app (bits true) W)) := by
  induction k with
  | zero => rintro m R W rfl; exact out_F1 false m R
  | succ k ih =>
    intro m R W h
    obtain ⟨V, h1, h2⟩ := h
    have top := h1 3 3 (fits_ctr.2 rfl)
    refine out_push (V := rep 3 [false] V) (a := 3 * k + 2) top ?_
    have := ih (m + 2) V W h2
    rw [show m + 2 + 2 * k = m + 2 * (k + 1) by omega] at this
    exact this

theorem ctr_Z {k : Nat} {R W : Tape} (h : COut (List.replicate k (ctr 0)) R W) :
    XOut (ctr k) (app (bits false) R) (app (bits true) W) := by
  intro m z f
  obtain rfl := fits_ctr.1 f
  exact (go_F10 (3 * k) m (app [false, false, false] R)).out (zero_out k m R W h)

theorem COut.join {c c' : List X} {R V W : Tape} (h : COut c R V) (h' : COut c' V W) : COut (c ++ c') R W := by
  induction c generalizing R with
  | nil => cases h; exact h'
  | cons x c ih => obtain ⟨U, h1, h2⟩ := h; exact ⟨U, h1, ih h2⟩

/-- **One letter.**  The row of counters `r` reads the letter `l` as `RowLaw.row` says. -/
theorem row_ok (r : List Nat) : ∀ (l : Bool) (R W : Tape), COut ((RowLaw.row l r).2.map ctr) R W →
    COut (r.map ctr) (app (bits l) R) (app (bits (RowLaw.row l r).1) W) := by
  induction r with
  | nil => rintro l R W rfl; rfl
  | cons a r ih =>
    intro l R W h
    simp only [RowLaw.row, List.map_append] at h ⊢
    obtain ⟨V, h1, h2⟩ := h.append
    refine ⟨_, ?_, ih _ V W h2⟩
    cases l with
    | true => obtain ⟨U, h3, rfl⟩ := h1; exact ctr_G h3
    | false => simp only [RowLaw.one, List.map_replicate] at h1; exact ctr_Z h1

/-- **A word of letters.** -/
theorem rows_ok (t : List Bool) : ∀ (r : List Nat) (R W : Tape), COut ((RowLaw.rows t r).2.map ctr) R W →
    COut (r.map ctr) (app (t.flatMap bits) R) (app ((RowLaw.rows t r).1.flatMap bits) W) := by
  induction t with
  | nil => intro r R W h; exact h
  | cons l t ih =>
    intro r R W h
    simp only [RowLaw.rows, List.flatMap_cons, ← app_app]
    exact row_ok r l _ _ (ih _ R W h)

end H103399
