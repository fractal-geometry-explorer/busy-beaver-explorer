import TM.Basic

/-!
# Few starts halt, for a map with few numbers before each number

`G` is a map on states that stops at some of them (`G x = none`), `μ x` is the size of a state.  Suppose that every state can be found
again from the next one and a code, that the states with `μ x < 2^m` use fewer than `C m` codes, and that one step makes `μ`
less than `2^g` times larger.  Then fewer than `(C (m + g R) + 1)^(R + 1)` of the states with `μ x < 2^m` stop within `R` rounds (`few`),
however many states of that size there are.

Used by `lean/Few.lean` of the five machines that follow a map of Doucette's kind (`D -> D + a/2 + v + c` for `D = 2^v a`), where the
code is mostly `v`.
-/

namespace TM.FewStarts

variable {α : Type}

/-- `x` stops after at most `R` rounds. -/
def Stops (G : α → Option α) : Nat → α → Prop
  | 0, x => G x = none
  | R + 1, x => G x = none ∨ ∃ y, G x = some y ∧ Stops G R y

/-- What the count needs.  `I` is an invariant of the states that are counted. -/
structure Coded (G : α → Option α) (I : α → Prop) (μ code : α → Nat) (C g : Nat) : Prop where
  inv : ∀ {x y}, I x → G x = some y → I y
  grow : ∀ {x y m}, I x → G x = some y → μ x < 2 ^ m → μ y < 2 ^ (m + g)
  code_lt : ∀ {x m}, I x → μ x < 2 ^ m → code x < C * m
  inj : ∀ {x x'}, I x → I x' → G x = G x' → code x = code x' → x = x'

/-- The state with a given code and next state, if there is one. -/
noncomputable def back (G : α → Option α) (I : α → Prop) (code : α → Nat) (o : Option α) (i : Nat) : List α :=
  open Classical in if h : ∃ x, I x ∧ G x = o ∧ code x = i then [h.choose] else []

theorem back_length (G : α → Option α) (I : α → Prop) (code : α → Nat) (o : Option α) (i : Nat) :
    (back G I code o i).length ≤ 1 := by
  unfold back; split <;> simp

theorem mem_back {G : α → Option α} {I : α → Prop} {μ code : α → Nat} {C g : Nat} (H : Coded G I μ code C g) {x : α} (hx : I x) :
    x ∈ back G I code (G x) (code x) := by
  have h : ∃ y, I y ∧ G y = G x ∧ code y = code x := ⟨x, hx, rfl, rfl⟩
  unfold back
  rw [dite_eq_left h]
  obtain ⟨a, b, c⟩ := h.choose_spec
  exact List.mem_singleton.2 (H.inj hx a b.symm c.symm)

theorem flatMap_length {β γ : Type} (f : β → List γ) {n : Nat} : ∀ (l : List β), (∀ b, (f b).length ≤ n) → (l.flatMap f).length ≤ l.length * n
  | [], _ => by simp
  | b :: l, h => by
    have := flatMap_length f l h
    have := h b
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

/-- All states with one of the first `n` codes whose next state is in a list, or that stop at once. -/
theorem layer {G : α → Option α} {I : α → Prop} {μ code : α → Nat} {C g : Nat} (H : Coded G I μ code C g) (n : Nat) (L : List α) :
    ∃ L' : List α, L'.length ≤ n * (L.length + 1) ∧
      ∀ x, I x → code x < n → (G x = none ∨ ∃ y, G x = some y ∧ y ∈ L) → x ∈ L' := by
  refine ⟨(List.range n).flatMap fun i => (none :: L.map some).flatMap fun o => back G I code o i, ?_, fun x hx hc h => ?_⟩
  · refine Nat.le_trans (flatMap_length (n := L.length + 1) _ _ fun i => ?_) (by simp)
    refine Nat.le_trans (flatMap_length (n := 1) _ _ fun o => back_length ..) (by simp)
  · refine List.mem_flatMap.2 ⟨code x, List.mem_range.2 hc, List.mem_flatMap.2 ⟨G x, ?_, mem_back H hx⟩⟩
    rcases h with h | ⟨y, h, hy⟩
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hy, rfl⟩)

/-- **Few starts halt.**  Fewer than `(C (m + g R) + 1)^(R + 1)` states with `μ x < 2^m` stop within `R` rounds. -/
theorem few {G : α → Option α} {I : α → Prop} {μ code : α → Nat} {C g : Nat} (H : Coded G I μ code C g) : ∀ R m,
    ∃ L : List α, L.length < (C * (m + g * R) + 1) ^ (R + 1) ∧ ∀ x, I x → μ x < 2 ^ m → Stops G R x → x ∈ L
  | 0, m => by
    obtain ⟨L, hl, h⟩ := layer H (C * m) []
    exact ⟨L, by simp at hl ⊢; omega, fun x hx hm hs => h x hx (H.code_lt hx hm) (.inl hs)⟩
  | R + 1, m => by
    obtain ⟨L, hl, h⟩ := few H R (m + g)
    obtain ⟨L', hl', h'⟩ := layer H (C * m) L
    refine ⟨L', ?_, fun x hx hm hs => h' x hx (H.code_lt hx hm) ?_⟩
    · rw [show m + g + g * R = m + g * (R + 1) by rw [Nat.mul_succ]; omega] at hl
      have h₁ := Nat.mul_le_mul_left (C * m) hl
      have h₂ : 0 < (C * (m + g * (R + 1)) + 1) ^ (R + 1) := Nat.pow_pos (by omega)
      have h₃ : C * m ≤ C * (m + g * (R + 1)) := Nat.mul_le_mul_left _ (by omega)
      have h₄ := Nat.mul_le_mul_right ((C * (m + g * (R + 1)) + 1) ^ (R + 1)) h₃
      rw [Nat.pow_succ _ (R + 1), Nat.mul_add, Nat.mul_one, Nat.mul_comm _ (C * (m + g * (R + 1)))]
      simp only [Nat.succ_eq_add_one] at h₁
      omega
    · rcases hs with hs | ⟨y, e, hs⟩
      · exact .inl hs
      · exact .inr ⟨y, e, h y (H.inv hx e) (H.grow hx e hm) hs⟩

#print axioms few

end TM.FewStarts
