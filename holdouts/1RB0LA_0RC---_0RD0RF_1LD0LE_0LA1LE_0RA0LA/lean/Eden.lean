import Atm
/-! Round starts that no move sequence produces.

No move of the arithmetic machine leaves a second block of exactly one cell (`next_sec1`), and a state with empty
stack, the frame off, first block at least 5 and second block exactly 4 can only come from a state with the frame on
and a second block of one cell (`next_to_x4`).  So a round start `[x, 4, ...]` with `x ≥ 5` is never the result of
one or more moves from a round start (`x4_not_reached`): such a start is not the end of any round. -/
namespace H97059
open TM

/-- The list has second entry 1. -/
def Sec1 (B : List Nat) : Prop := B.tail.head? = some 1

theorem bump3_head (rest : List Nat) : (bump3 rest).head? ≠ some 1 := by
  cases rest <;> simp [bump3]

theorem shortEnd_sec1 (t : Nat) (sp : Sep) (X : List (Nat × Sep)) (a' : AState)
    (h : shortEnd t sp X = some a') : ¬ Sec1 a'.blocks := by
  unfold shortEnd at h
  split at h <;> first | (cases h; done) | (cases h; intro e; simp [Sec1] at e)

theorem shortEnd_x4 (t : Nat) (sp : Sep) (X : List (Nat × Sep)) (S : List (Nat × Sep)) (f : Bool) (x : Nat) (T : List Nat)
    (h : shortEnd t sp X = some ⟨S, f, x :: 4 :: T⟩) : False := by
  unfold shortEnd at h
  split at h <;> first | (cases h; done) | (simp at h)

theorem sweepA_sec1 : ∀ (B : List Nat) (t : Nat) (sp : Sep) (X : List (Nat × Sep)) (s : Nat) (a' : AState),
    sweepA t sp X s B = some a' → ¬ Sec1 a'.blocks := by
  intro B
  induction B with
  | nil =>
    intro t sp X s a' h
    unfold sweepA at h
    split at h
    · split at h
      · cases h; intro e; simp [Sec1] at e
      · cases h
    · split at h
      · cases h; intro e; simp [Sec1] at e
      · exact shortEnd_sec1 _ _ _ _ h
  | cons c rest ih =>
    intro t sp X s a' h
    unfold sweepA at h
    split at h
    · split at h
      · exact ih _ _ _ _ _ h
      · cases h
    · split at h
      · split at h
        · cases h; intro e
          simp [Sec1] at e; exact bump3_head _ e
        · unfold shortLand at h
          split at h
          · cases h; intro e
            simp [Sec1] at e; exact bump3_head _ e
          · cases h
      · cases h

/-- A sweep does not end with empty stack and the frame off on blocks `[x, 4, ...]` (a sweep that has crossed a
block has a run below its mark). -/
theorem sweepA_x4 : ∀ (B : List Nat) (t : Nat) (sp : Sep) (X : List (Nat × Sep)) (s : Nat)
    (x : Nat) (T : List Nat), (sp = .mark → X ≠ []) →
    sweepA t sp X s B = some ⟨[], false, x :: 4 :: T⟩ → False := by
  intro B
  induction B with
  | nil =>
    intro t sp X s x T hs h
    unfold sweepA at h
    split at h
    · split at h <;> cases h
    · split at h
      · cases h
      · exact shortEnd_x4 _ _ _ _ _ _ _ h
  | cons c rest ih =>
    intro t sp X s x T hs h
    unfold sweepA at h
    split at h
    · split at h
      · exact ih _ _ _ _ _ _ (fun _ => by simp) h
      · cases h
    · split at h
      · split at h
        · cases h
        · unfold shortLand at h
          split at h
          · simp at h; exact hs rfl h.1
          · cases h
      · cases h

/-- No move leaves a second block of exactly one cell. -/
theorem next_sec1 (a a' : AState) (h : next a = some a') : ¬ Sec1 a'.blocks := by
  unfold next at h
  split at h
  all_goals first
    | exact sweepA_sec1 _ _ _ _ _ _ h
    | (cases h; done)
    | (cases h; intro e; simp [Sec1] at e)

/-- The only moves into `⟨[], false, [x, 4, ...]⟩` with `x ≥ 5` come from the frame on a second block of one cell. -/
theorem next_to_x4 (b : AState) (x : Nat) (T : List Nat) (hx : 5 ≤ x)
    (h : next b = some ⟨[], false, x :: 4 :: T⟩) : b.frame = true ∧ Sec1 b.blocks := by
  unfold next at h
  split at h
  all_goals first
    | exact (sweepA_x4 _ _ _ _ _ _ _ (by simp) h).elim
    | (cases h; done)
    | (simp at h; done)
    | (simp at h; omega)
    | (refine ⟨rfl, ?_⟩; simp at h; simp [Sec1]; omega)

theorem iterA_last : ∀ (n : Nat) (a c : AState), iterA (n + 1) a = some c → ∃ b, iterA n a = some b ∧ next b = some c := by
  intro n
  induction n with
  | zero =>
    intro a c h
    refine ⟨a, rfl, ?_⟩
    simp only [iterA] at h
    cases e : next a with
    | none => rw [e] at h; cases h
    | some a₁ => rw [e] at h; simpa using h
  | succ n ih =>
    intro a c h
    have h' : iterA (n + 1 + 1) a = some c := h
    simp only [iterA] at h'
    cases e : next a with
    | none => rw [e] at h'; cases h'
    | some a₁ =>
      rw [e] at h'
      obtain ⟨b, hb, hn⟩ := ih a₁ c (by simpa [iterA] using h')
      refine ⟨b, ?_, hn⟩
      show iterA (n + 1) a = some b
      simp only [iterA, e]; exact hb

/-- A round start `[x, 4, ...]` with `x ≥ 5` is not the result of any moves from a round start: no round ends
there (nor does any longer run of the arithmetic machine). -/
theorem x4_not_reached (n : Nat) (B : List Nat) (x : Nat) (T : List Nat) (hx : 5 ≤ x) :
    iterA (n + 1) ⟨[], false, B⟩ ≠ some ⟨[], false, x :: 4 :: T⟩ := by
  intro h
  obtain ⟨b, hb, hn⟩ := iterA_last _ _ _ h
  obtain ⟨hf, hs⟩ := next_to_x4 b x T hx hn
  cases n with
  | zero =>
    have : b = ⟨[], false, B⟩ := by simpa [iterA] using hb.symm
    subst this; cases hf
  | succ n =>
    obtain ⟨b0, _, h0⟩ := iterA_last _ _ _ hb
    exact next_sec1 _ _ h0 hs

end H97059
