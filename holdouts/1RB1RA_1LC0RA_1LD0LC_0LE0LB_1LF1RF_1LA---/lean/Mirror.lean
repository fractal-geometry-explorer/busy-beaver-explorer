import Machine

/-! # The mirror image of 1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---

The same table with left and right exchanged, so that the tape grows to the left as in the other ray machines and their
files can be used.  `halts_iff`: the machine halts from blank tape if and only if its mirror image does. -/

namespace H25733m

open TM

abbrev St := H25733.St

/-- The table with left and right exchanged. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .L, .B)
  | .A, true => some (true, .L, .A)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .L, .A)
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .R, .C)
  | .D, false => some (false, .R, .E)
  | .D, true => some (false, .R, .B)
  | .E, false => some (true, .R, .F)
  | .E, true => some (true, .L, .F)
  | .F, false => some (true, .R, .A)
  | .F, true => none

abbrev Config := TM.Cfg St
abbrev step := TM.step trans
abbrev steps := TM.steps trans
abbrev fstep := TM.fstep trans
abbrev fsteps := TM.fsteps trans
/-- The configuration of the mirror image's run from blank tape. -/
abbrev init : Config := TM.blankCfg .A
/-- The mirror image halts from blank tape. -/
abbrev HaltsFromBlank : Prop := TM.Halts trans init

def flipD : Dir → Dir
  | .L => .R
  | .R => .L

/-- The mirror image of a configuration: the head stays on its cell, the sides swap. -/
def mir (c : Config) : Config := ⟨tail c.r, cons (c.r 0) c.l, c.st⟩

theorem step_mir (c : Config) : TM.step trans (mir c) = (TM.step H25733.trans c).map mir := by
  have hδ : ∀ q b, trans q b = (H25733.trans q b).map (fun t => (t.1, flipD t.2.1, t.2.2)) := by
    intro q b; cases q <;> cases b <;> rfl
  have ct : ∀ s : Tape, cons (s 0) (tail s) = s := by intro s; funext n; cases n <;> rfl
  obtain ⟨l, r, q⟩ := c
  rcases h : H25733.trans q (r 0) with _ | ⟨w, d, s⟩
  · simp [TM.step, mir, hδ, h]
  · cases d
    · simp [TM.step, mir, hδ, h, flipD]
      exact (ct l).symm
    · simp [TM.step, mir, hδ, h, flipD]

theorem steps_mir (n : Nat) (c : Config) : TM.steps trans n (mir c) = (TM.steps H25733.trans n c).map mir := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [TM.steps, step_mir c]
    rcases TM.step H25733.trans c with _ | c'
    · rfl
    · exact ih c'

/-- The machine halts from blank tape if and only if its mirror image does. -/
theorem halts_iff : H25733.HaltsFromBlank ↔ HaltsFromBlank := by
  have hb : mir init = init := by
    show (⟨tail blank, cons false blank, _⟩ : Config) = ⟨blank, blank, _⟩
    rw [TM.cons_false_blank]; rfl
  constructor
  · rintro ⟨n, d, hd, hh⟩
    refine ⟨n, mir d, ?_, by rw [step_mir, hh]; rfl⟩
    have := steps_mir n init
    rw [hb, hd] at this; exact this
  · rintro ⟨n, d', hd', hh'⟩
    have := steps_mir n init
    rw [hb, hd'] at this
    rcases h : TM.steps H25733.trans n init with _ | d
    · rw [h] at this; cases this
    · rw [h] at this
      cases this
      refine ⟨n, d, h, ?_⟩
      rw [step_mir] at hh'
      rcases h2 : TM.step H25733.trans d with _ | e
      · rfl
      · rw [h2] at hh'; cases hh'

end H25733m
