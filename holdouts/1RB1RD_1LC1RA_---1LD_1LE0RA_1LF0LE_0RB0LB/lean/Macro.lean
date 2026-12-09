import Rules
import Blank

/-!
# 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB: the sweep reduces to the region, and the only way to halt

* `sweep`: a visit is `X 1 (01011101)^n B> 0^inf` (the head extends the tape in state B). If the run of the region
  `X`, entered in state C on `X 1 | 1 T`, comes back in state A onto `T` without ever having looked at `T`, then the
  whole sweep takes the visit with block `n` to the visit with the new region `X'` and the same `n`, for every `n`.
  So the block is inert and the sweep map acts on the region alone.
* `halt_pattern`, `halts_iff_pattern`: the machine halts from blank tape iff it reaches E reading a 0 whose three left
  neighbours are 1, 0, 0 (then E0, F1, B0 and C reads 0). Inside a region of pairs (x,1) there is no `0 0`, so this
  can only happen at the far end of the tape.
-/

namespace H44742

open TM

/-- The block word, in left-tape order (nearest the head first): the tape read leftwards from the head. -/
def W : List Bool := [true, false, true, true, true, false, true, false]

/-- The block after the leftward pass, in right-tape order. -/
def Y : List Bool := [false, true, false, false, false, true, true, true]

/-- A visit: left of the head `X 1 (01011101)^n`, the head in state B on blank tape. -/
def visit (X : Tape) (n : Nat) : Config := ⟨rep n W (cons true X), blank, .B⟩

/-- One sweep, for every block length `n`, given the run of the region alone (which may not look at `T`). -/
theorem sweep (X X' : Tape) (s : Nat)
    (h : ∀ T : Tape, steps s ⟨X, cons true (cons true T), .C⟩ = some ⟨X', T, .A⟩) (n : Nat) :
    steps (8 * n + 1 + s + (12 * n + 1)) (visit X n) = some (visit X' n) := by
  have h1 : steps (8 * n + 1) (visit X n) = some ⟨X, cons true (cons true (rep n Y blank)), .C⟩ := by
    have := block_left n X blank
    rw [cons_false_blank] at this
    exact this
  have h2 := h (rep n Y blank)
  have h3 : steps (12 * n + 1) ⟨X', rep n Y blank, .A⟩ = some (visit X' n) := by
    have := block_right n X' blank
    rw [cons_false_blank] at this
    have e : cons true (rep n [false, true, true, true, false, true, false, true] X') = rep n W (cons true X') :=
      rep_rotate n [true] [false, true, true, true, false, true, false, true] W rfl X'
    rw [e] at this
    exact this
  exact steps_seq trans (steps_seq trans h1 h2) h3

/-- The halting pattern: E on a 0 with 1, 0, 0 to its left halts after three more steps. -/
theorem halt_pattern (L R : Tape) :
    steps 3 ⟨cons true (cons false (cons false L)), cons false R, .E⟩
      = some ⟨L, cons false (cons true (cons false (cons true R))), .C⟩ ∧
    step ⟨L, cons false (cons true (cons false (cons true R))), .C⟩ = none := ⟨rfl, rfl⟩

theorem tape_eta (s : Tape) : s = cons (s 0) (tail s) := by
  funext k; cases k <;> rfl

theorem steps_last (n : Nat) (c c' : Config) (h : steps (n + 1) c = some c') :
    ∃ c'', steps n c = some c'' ∧ step c'' = some c' := by
  induction n generalizing c with
  | zero =>
    refine ⟨c, rfl, ?_⟩
    cases hs : step c with
    | none => simp [steps, TM.steps, hs] at h
    | some d =>
      have : steps 1 c = steps 0 d := steps_succ_of_step trans 0 hs
      rw [this] at h
      simp [steps, TM.steps] at h
      rw [← h]
  | succ n ih =>
    cases hs : step c with
    | none =>
      have : steps (n + 1 + 1) c = none := by simp [steps, TM.steps, hs]
      rw [this] at h; cases h
    | some d =>
      have e : steps (n + 1 + 1) c = steps (n + 1) d := steps_succ_of_step trans (n + 1) hs
      rw [e] at h
      obtain ⟨c'', h1, h2⟩ := ih d h
      have e' : steps (n + 1) c = steps n d := steps_succ_of_step trans n hs
      exact ⟨c'', by rw [e']; exact h1, h2⟩

theorem into_C (c c' : Config) (h : step c = some c') (hs : c'.st = .C) :
    c.st = .B ∧ c.r 0 = false ∧ c'.r 0 = c.l 0 := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp [step, TM.step, trans, hr] at h <;> subst h <;> simp_all

theorem into_B (c c' : Config) (h : step c = some c') (hs : c'.st = .B) :
    (c.st = .A ∧ c'.l 0 = true) ∨ (c.st = .F ∧ c.r 0 = false ∧ c'.r 0 = c.r 1) ∨
    (c.st = .F ∧ c.r 0 = true ∧ c'.r 0 = c.l 0 ∧ c'.l 0 = c.l 1) := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp [step, TM.step, trans, hr] at h <;> subst h <;> simp_all <;> rfl

theorem into_F (c c' : Config) (h : step c = some c') (hs : c'.st = .F) :
    c.st = .E ∧ c.r 0 = false ∧ c'.r 0 = c.l 0 ∧ c'.r 1 = true ∧ c'.l 0 = c.l 1 ∧ c'.l 1 = c.l 2 := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp [step, TM.step, trans, hr] at h <;> subst h <;> simp_all <;> exact ⟨rfl, rfl⟩

/-- The machine halts from blank tape iff it reaches E on a 0 with the cells 1, 0, 0 to its left. -/
theorem halts_iff_pattern : HaltsFromBlank ↔
    ∃ n c, steps n init = some c ∧ c.st = .E ∧ c.r 0 = false ∧ c.l 0 = true ∧ c.l 1 = false ∧ c.l 2 = false := by
  constructor
  · rintro ⟨N, c, hN, hc⟩
    obtain ⟨hcs, hcr⟩ := (step_none_iff c).1 hc
    cases N with
    | zero => simp [TM.steps, init] at hN; subst hN; cases hcs
    | succ N1 =>
    obtain ⟨c1, h1, s1⟩ := steps_last N1 _ _ hN
    obtain ⟨c1s, c1r, e1⟩ := into_C c1 c s1 hcs
    cases N1 with
    | zero => simp [steps, TM.steps, init] at h1; subst h1; cases c1s
    | succ N2 =>
    obtain ⟨c2, h2, s2⟩ := steps_last N2 _ _ h1
    rcases into_B c2 c1 s2 c1s with ⟨_, hl⟩ | ⟨c2s, c2r, e2⟩ | ⟨c2s, c2r, e2, e2'⟩
    · rw [hl] at e1; rw [e1] at hcr; cases hcr
    · cases N2 with
      | zero => simp [steps, TM.steps, init] at h2; subst h2; cases c2s
      | succ N3 =>
      obtain ⟨c3, h3, s3⟩ := steps_last N3 _ _ h2
      obtain ⟨-, -, -, f1, -, -⟩ := into_F c3 c2 s3 c2s
      rw [f1] at e2; rw [e2] at c1r; cases c1r
    · cases N2 with
      | zero => simp [steps, TM.steps, init] at h2; subst h2; cases c2s
      | succ N3 =>
      obtain ⟨c3, h3, s3⟩ := steps_last N3 _ _ h2
      obtain ⟨c3s, c3r, f0, -, f2, f3⟩ := into_F c3 c2 s3 c2s
      refine ⟨N3, c3, h3, c3s, c3r, ?_, ?_, ?_⟩
      · rw [← f0]; exact c2r
      · rw [← f2, ← e2]; exact c1r
      · rw [← f3, ← e2', ← e1]; exact hcr
  · rintro ⟨n, c, hn, hs, hr, h0, h1, h2⟩
    obtain ⟨l, r, s⟩ := c
    simp only at hs hr h0 h1 h2
    subst hs
    have el : l = cons true (cons false (cons false (tail (tail (tail l))))) := by
      funext k; rcases k with _ | _ | _ | k
      · exact h0
      · exact h1
      · exact h2
      · rfl
    have er : r = cons false (tail r) := by
      funext k; rcases k with _ | k
      · exact hr
      · rfl
    rw [el, er] at hn
    obtain ⟨p1, p2⟩ := halt_pattern (tail (tail (tail l))) (tail r)
    exact ⟨n + 3, _, steps_seq trans hn p1, p2⟩

end H44742
