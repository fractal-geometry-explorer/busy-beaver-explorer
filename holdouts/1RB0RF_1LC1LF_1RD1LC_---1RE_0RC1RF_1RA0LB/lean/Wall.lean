import Machine

/-!
# 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB at three 0s in a row

By `halts_iff` (`HaltTurn.lean`) a halt needs three 0s to the right of the head.  Here is what the head does when it reaches them: in
states C, D and E it halts, in states A, B and F it fills them, all or in part.  `wall_run_one`: when `0 F> 1 0 0` makes three 0s and
the run of 1s before the head's left 0 is a single 1, they are filled nine steps later.  `wall_run`: in the run from blank tape that run
of 1s is a single 1 or has at least four 1s.
-/

namespace H39952

open TM

/-- Reaching three 0s in state C, D or E halts. -/
theorem wall_halts (s : St) (hs : s = .C ∨ s = .D ∨ s = .E) (L R : Tape) :
    ∃ n, steps n ⟨L, cons false (cons false (cons false R)), s⟩ = none := by
  rcases hs with h | h | h <;> subst h
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩

/-- Reaching three 0s in state F fills all three. -/
theorem wall_F (L R : Tape) :
    steps 3 ⟨L, cons false (cons false (cons false R)), .F⟩ = some ⟨cons true L, cons true (cons true R), .C⟩ := rfl

/-- Reaching three 0s in state A fills the first two. -/
theorem wall_A (L R : Tape) :
    steps 2 ⟨L, cons false (cons false (cons false R)), .A⟩ = some ⟨L, cons true (cons true (cons false R)), .C⟩ := rfl

/-- Reaching three 0s in state B fills the first one. -/
theorem wall_B (l : Bool) (L R : Tape) :
    steps 1 ⟨cons l L, cons false (cons false (cons false R)), .B⟩ = some ⟨L, cons l (cons true (cons false (cons false R))), .C⟩ := rfl

/-- `0 1 0 F> 1 0 0` makes three 0s and fills them nine steps later. -/
theorem wall_run_one (L R : Tape) :
    steps 1 ⟨cons false (cons true (cons false L)), cons true (cons false (cons false R)), .F⟩ =
        some ⟨cons true (cons false L), cons false (cons false (cons false (cons false R))), .B⟩ ∧
      steps 9 ⟨cons false (cons true (cons false L)), cons true (cons false (cons false R)), .F⟩ =
        some ⟨cons true (cons true (cons true (cons true L))), cons true (cons true R), .C⟩ := ⟨rfl, rfl⟩

/-- What each state knows about the cells next to the head. -/
def Near (c : Config) : Prop :=
  match c.st with
  | .A => c.r 0 = false ∨ c.r 1 = false ∨ (c.l 0 = true ∧ (c.l 1 = false ∨ (c.l 1 = true ∧ c.l 2 = true ∧ c.l 3 = true)))
  | .B => c.l 0 = true ∨ c.r 1 = false
  | .C => True
  | .D => c.l 0 = true
  | .E => c.l 0 = true ∧ c.l 1 = true
  | .F => (c.r 0 = true → c.l 0 = false → c.r 1 = true ∨
      (c.l 1 = true ∧ (c.l 2 = false ∨ (c.l 2 = true ∧ c.l 3 = true ∧ c.l 4 = true)))) ∧
    (c.r 0 = false → c.l 0 = false ∨ (c.l 0 = true ∧ c.l 1 = true ∧ c.l 2 = true) ∨ c.r 1 = false ∨ c.r 2 = false)

theorem near_step {c d : Config} (hc : Near c) (h : step c = some d) : Near d := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases h0 : r 0 <;> simp [step, TM.step, trans, h0] at h <;> subst h <;> simp only [Near, h0] at hc ⊢
  · exact .inl rfl
  · refine ⟨fun h1 _ => ?_, fun _ => .inl rfl⟩
    rcases hc with hc | hc | hc
    · cases hc
    · rw [show r 1 = true from h1] at hc; cases hc
    · exact .inr hc
  · refine ⟨fun _ h1 => .inl rfl, fun h1 => ?_⟩
    rcases hc with hc | hc
    · rw [show l 0 = false from h1] at hc; cases hc
    · exact .inr (.inr (.inr hc))
  · rfl
  · exact ⟨rfl, hc⟩
  · exact ⟨fun _ h1 => (nomatch h1), fun _ => .inr (.inl ⟨rfl, hc⟩)⟩
  · rcases hc.2 trivial with h1 | h1 | h1 | h1
    · exact .inr (.inr ⟨rfl, .inl h1⟩)
    · exact .inr (.inr ⟨rfl, .inr h1⟩)
    · exact .inl h1
    · exact .inr (.inl h1)
  · exact .inr rfl

theorem near_steps : ∀ (n : Nat) {c d : Config}, Near c → steps n c = some d → Near d
  | 0, _, _, hc, h => by cases h; exact hc
  | n + 1, c, d, hc, h => by
    cases h1 : step c with
    | none => rw [steps, TM.steps, show TM.step trans c = none from h1] at h; cases h
    | some e => rw [steps, TM.steps_succ_of_step trans n h1] at h; exact near_steps n (near_step hc h1) h

/-- In the run from blank tape, when F reads a 1 with a 0 on each side of it, the run of 1s behind the left 0 is a single 1 or has at
least four 1s.  So three 0s made in this way never stand behind a run of two or three 1s. -/
theorem wall_run {n : Nat} {c : Config} (h : steps n init = some c) (hs : c.st = .F) (h0 : c.r 0 = true) (hl : c.l 0 = false)
    (hr : c.r 1 = false) : c.l 1 = true ∧ (c.l 2 = false ∨ (c.l 2 = true ∧ c.l 3 = true ∧ c.l 4 = true)) := by
  have hn : Near c := near_steps n (c := init) (.inl rfl) h
  simp only [Near, hs] at hn
  rcases hn.1 h0 hl with h1 | h1
  · rw [hr] at h1; cases h1
  · exact h1

end H39952
