import Machine

/-!
# One lap of 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF on a window of arbitrary bits

Hand-written (thread "Write rule tables for four unproved machines").  Kernel only; every statement holds for
all tapes outside the window.

At the right end the tape is read as pairs (bit, 1).  A rightward sweep in D complements every bit and moves the
frame by one cell (`d_sweep`), the turn at the right end adds one cell (`right_turn`), and the way back is an
increment `inc` of the bit string read from the right end (`b_sweep`: B skips 1s to the first 0, toggles the bit
after it, stops if that bit became 0 and goes on otherwise), after which F runs left over the frame without
changing it (`f_sweep`).  `lap` puts the four together: one lap replaces the bit string `V` by `inc (not V)`,
as long as the carry of `inc` stops inside the window.
-/

namespace H147101

open TM

/-- The second configuration is reached from the first in some number of steps. -/
def Rch (c c' : Config) : Prop := ∃ n, TM.steps trans n c = some c'

theorem Rch.refl (c : Config) : Rch c c := ⟨0, rfl⟩

theorem Rch.trans {c₁ c₂ c₃ : Config} (h₁ : Rch c₁ c₂) (h₂ : Rch c₂ c₃) : Rch c₁ c₃ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨a + b, steps_seq H147101.trans ha hb⟩

/-- Bits as pairs (bit, 1) on the right of the head, far bit first (tape order). -/
def encD : List Bool → Tape → Tape
  | [], R => R
  | v :: vs, R => cons v (cons true (encD vs R))

/-- Bits as pairs on the left of the head, nearest first: the bit, then the 1 to its left. -/
def encL : List Bool → Tape → Tape
  | [], L => L
  | w :: ws, L => cons w (cons true (encL ws L))

/-- What a leftward pass leaves on its right: each bit with the 1 to its right. -/
def revR : List Bool → Tape → Tape
  | [], R => R
  | w :: ws, R => revR ws (cons w (cons true R))

/-- What the D sweep leaves on its left: each pair (v, 1) has become (1, not v). -/
def outD : List Bool → Tape → Tape
  | [], L => L
  | v :: vs, L => outD vs (cons (!v) (cons true L))

/-- The increment, on bits listed from the right end: skip 1s to the first 0, toggle the next bit, stop if it
became 0, go on if it became 1.  `none` when the carry leaves the list. -/
def inc : List Bool → Option (List Bool)
  | [] => none
  | true :: ws => (inc ws).map (true :: ·)
  | [false] => none
  | false :: true :: ws => some (false :: false :: ws)
  | false :: false :: ws => (inc ws).map (fun us => false :: true :: us)

theorem outD_eq (vs : List Bool) (L : Tape) : outD vs L = encL (vs.map (!·)).reverse L := by
  suffices h : ∀ (vs ws : List Bool) (L : Tape),
      outD vs (encL ws L) = encL ((vs.map (!·)).reverse ++ ws) L by
    have := h vs [] L; simpa [encL] using this
  intro vs
  induction vs with
  | nil => intro ws L; rfl
  | cons v vs ih =>
    intro ws L
    have := ih ((!v) :: ws) L
    simpa [outD, encL, List.append_assoc] using this

theorem revR_eq (ws : List Bool) (R : Tape) : revR ws R = encD ws.reverse R := by
  suffices h : ∀ (ws us : List Bool) (R : Tape), revR ws (encD us R) = encD (ws.reverse ++ us) R by
    have := h ws [] R; simpa [encD] using this
  intro ws
  induction ws with
  | nil => intro us R; rfl
  | cons w ws ih =>
    intro us R
    have := ih (w :: us) R
    simpa [revR, encD, List.append_assoc] using this

/-- **The rightward sweep**: D complements every bit of the window; each pair (v, 1) becomes (1, not v). -/
theorem d_sweep (vs : List Bool) : ∀ L R : Tape,
    Rch ⟨L, encD vs R, .D⟩ ⟨outD vs L, R, .D⟩ := by
  induction vs with
  | nil => intro L R; exact Rch.refl _
  | cons v vs ih =>
    intro L R
    refine Rch.trans ?_ (ih _ R)
    cases v
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩

/-- **The turn at the right end**: the tape grows by one cell and B starts back. -/
theorem right_turn (L R : Tape) :
    Rch ⟨L, cons true (cons false (cons false R)), .D⟩
      ⟨L, cons true (cons true (cons false R)), .B⟩ := ⟨6, rfl⟩

/-- **F runs home** over the frame and leaves it as it was. -/
theorem f_sweep (ws : List Bool) : ∀ L R : Tape,
    Rch ⟨encL ws L, cons true R, .F⟩ ⟨L, cons true (revR ws R), .F⟩ := by
  induction ws with
  | nil => intro L R; exact Rch.refl _
  | cons w ws ih =>
    intro L R
    refine Rch.trans ?_ (ih L _)
    cases w
    · exact ⟨4, rfl⟩
    · exact ⟨2, rfl⟩

/-- **The way back is an increment**: B carries, F runs home. -/
theorem b_sweep : ∀ (ws us : List Bool), inc ws = some us → ∀ L R : Tape,
    Rch ⟨encL ws L, cons true R, .B⟩ ⟨L, cons true (revR us R), .F⟩
  | [], _, h => by simp [inc] at h
  | true :: ws, us, h => by
    intro L R
    cases h' : inc ws with
    | none => simp [inc, h'] at h
    | some us' =>
      have e : us = true :: us' := by simp [inc, h'] at h; exact h.symm
      subst e
      exact Rch.trans ⟨2, rfl⟩ (b_sweep ws us' h' L _)
  | [false], _, h => by simp [inc] at h
  | false :: true :: ws, us, h => by
    intro L R
    have e : us = false :: false :: ws := by simp [inc] at h; exact h.symm
    subst e
    exact Rch.trans ⟨4, rfl⟩ (f_sweep ws L _)
  | false :: false :: ws, us, h => by
    intro L R
    cases h' : inc ws with
    | none => simp [inc, h'] at h
    | some us' =>
      have e : us = false :: true :: us' := by simp [inc, h'] at h; exact h.symm
      subst e
      exact Rch.trans ⟨6, rfl⟩ (b_sweep ws us' h' L _)

/-- **One lap on a window.**  D enters a window of pairs (v, 1) that ends the tape (`1 0 0` after it); when the
machine is next left of the window, in F, the bits read from the right end have gone from `W = not V` to
`inc W`, the tape is one cell longer, and everything outside the window is untouched. -/
theorem lap (vs us : List Bool) (h : inc (vs.map (!·)).reverse = some us) (L R : Tape) :
    Rch ⟨L, encD vs (cons true (cons false (cons false R))), .D⟩
      ⟨L, cons true (encD us.reverse (cons true (cons false R))), .F⟩ := by
  refine Rch.trans (d_sweep vs L _) ?_
  refine Rch.trans (right_turn _ R) ?_
  rw [outD_eq, ← revR_eq]
  exact b_sweep _ us h L _

end H147101
