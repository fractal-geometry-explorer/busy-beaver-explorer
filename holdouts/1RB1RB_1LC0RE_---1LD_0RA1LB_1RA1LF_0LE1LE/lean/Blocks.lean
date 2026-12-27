import Round
import TM.PairBlocks

/-!
# Whole blocks of rounds

Leave out the special cases for short blocks in `next` (Round.lean) and allow `i = 0`: with `u = j`, `v = i` the rounds
become the plain map of `TM.PairBlocks` (`par`).  The two orbits visit the same round starts; where a count of the plain
map is 0, `next` has another round start in its place, or none (`tie`).  So a long run of the plain map by whole
blocks (`far`) is a run of the machine (`far_steps`).
-/

namespace H159080

open TM

/-- The plain map: `u < v`: `(3u + 2 or 3, v - u - 1)`; `u ≥ v + 2`: `(3v + 3 or 5, u - v - 2)` and the family changes. -/
def par : PairBlocks.Par where
  κ₀ := 2
  κ₁ := 3
  β₀ := 3
  β₁ := 5
  δ := 0
  hκ₀ := by omega
  hκ₁ := by omega
  hβ₀ := by omega
  hβ₁ := by omega
  hδ := by omega

/-- The plain start: `R1 1 5`, the round start number 1 (`next 3 1 false`). -/
def start0 : PairBlocks.St := (false, 5, 1)

theorem start_dom : PairBlocks.Dom start0 := by simp only [PairBlocks.Dom, start0]; omega

/-- What a pair of the plain orbit says about the orbit of the machine: the same pair if `v ≥ 1`; if `v = 0`, the
machine's orbit has the pair that follows. -/
def Tie (n : Nat) : PairBlocks.St → Prop
  | (J, u, v) => 3 ≤ u ∧
      ((1 ≤ v ∧ ∃ k i j, n + 2 ≤ 2 * k ∧ orb k = some (i, j, J) ∧ (i : Int) = v ∧ (j : Int) = u) ∨
       (v = 0 ∧ ∃ k i, n + 3 ≤ 2 * k ∧ orb k = some (i, if J then 5 else 3, !J) ∧ (i : Int) = u - 2))

theorem next_sub {i j : Nat} (J : Bool) (h : j + 2 ≤ i) :
    next i j J = some (i - j - 1, 3 * j + (if J then 3 else 2), J) := by
  unfold next
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  cases J <;> rfl

theorem next_turn {i j : Nat} (J : Bool) (h : i + 3 ≤ j) :
    next i j J = some (j - i - 2, 3 * i + (if J then 5 else 3), !J) := by
  unfold next
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  cases J <;> rfl

theorem next_one (j : Nat) (J : Bool) :
    next (j + 1) j J = if J then some (3 * j + 3, 1, false) else some (3 * j, 3, true) := by
  unfold next
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  cases J <;> simp only [Bool.false_eq_true, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq, and_true] <;> omega

theorem next_two (i : Nat) (J : Bool) :
    next i (i + 2) J = if J then some (3 * i + 3, 3, true) else some (3 * i + 3, 1, false) := by
  unfold next
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  cases J <;> rfl

theorem orb_succ {k i j : Nat} {J : Bool} (h : orb k = some (i, j, J)) : orb (k + 1) = next i j J := by
  simp only [orb, h]

theorem tie_next {n : Nat} {s t : PairBlocks.St} (h : Tie n s) (hn : PairBlocks.next par s = some t) :
    Tie (n + 1) t := by
  obtain ⟨J, u, v⟩ := s
  obtain ⟨hu, ⟨hv, k, i, j, hk, ho, hi, hj⟩ | ⟨hv, k, i, hk, ho, hi⟩⟩ := h
  · subst hi hj
    have hs := orb_succ ho
    simp only [PairBlocks.next] at hn
    split at hn
    · cases hn
    · split at hn
      · cases hn
        simp only [PairBlocks.Par.κ, par]
        refine ⟨by cases J <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega, ?_⟩
        by_cases h1 : i = j + 1
        · right
          subst h1
          rw [next_one] at hs
          refine ⟨by omega, ?_⟩
          cases J <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false] at hs ⊢
          · exact ⟨k + 1, _, by omega, hs, by omega⟩
          · have hs' := orb_succ hs
            rw [next_sub false (by omega)] at hs'
            exact ⟨k + 1 + 1, _, by omega, hs', by omega⟩
        · left
          rw [next_sub J (by omega)] at hs
          refine ⟨by omega, k + 1, _, _, by omega, hs, by omega, ?_⟩
          cases J <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
      · cases hn
        simp only [PairBlocks.Par.β, par]
        refine ⟨by cases J <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega, ?_⟩
        by_cases h1 : j = i + 2
        · right
          subst h1
          rw [next_two] at hs
          refine ⟨by omega, ?_⟩
          cases J <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false] at hs ⊢
          · have hs' := orb_succ hs
            rw [next_sub false (by omega)] at hs'
            exact ⟨k + 1 + 1, _, by omega, hs', by omega⟩
          · exact ⟨k + 1, _, by omega, hs, by omega⟩
        · left
          rw [next_turn J (by omega)] at hs
          refine ⟨by omega, k + 1, _, _, by omega, hs, by omega, ?_⟩
          cases J <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  · subst hv
    simp only [PairBlocks.next] at hn
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hn
    cases hn
    simp only [PairBlocks.Par.β, par]
    refine ⟨by cases J <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega, Or.inl ⟨by omega, k, i, _, by omega, ho, by omega, ?_⟩⟩
    cases J <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem tie : ∀ n s, PairBlocks.orbit par start0 n = some s → Tie n s := by
  intro n
  induction n with
  | zero =>
    intro s h
    cases h
    exact ⟨by omega, Or.inl ⟨by omega, 1, 1, 5, by omega, rfl, rfl, rfl⟩⟩
  | succ n ih =>
    intro s h
    simp only [PairBlocks.orbit] at h
    cases ho : PairBlocks.orbit par start0 n with
    | none => rw [ho] at h; cases h
    | some r => rw [ho] at h; exact tie_next (ih r ho) h

/-- Reaching the round start with counts `i, j` takes at least `2 (i + j)` steps. -/
theorem steps_big {m i j : Nat} {J : Bool} (hi : 1 ≤ i) (h : steps m init = some (Rc i j J)) : 2 * (i + j) ≤ m := by
  refine Classical.byContradiction fun hc => ?_
  have hz := fun i h' => (PairBlocks.support trans m 0 _ (fun i _ => ⟨rfl, rfl⟩) h i h').1
  have hr : (rep j tt (cons false (rep i tt blank))) (2 * j + (2 * i - 1 + 1)) = true := by
    rw [PairBlocks.rep_pairs _ j, PairBlocks.rep_one_after]
    exact PairBlocks.rep_pair blank i (2 * i - 1) (by omega)
  cases J
  · have := hz (2 * j + (2 * i - 1 + 1) + 3) (by omega)
    exact absurd (hr.symm.trans this) (by decide)
  · have := hz (2 * j + (2 * i - 1 + 1) + 6) (by omega)
    exact absurd (hr.symm.trans this) (by decide)

theorem orb_before {n : Nat} : ∀ i, orb (n + i) ≠ none → orb n ≠ none := by
  intro i
  induction i with
  | zero => exact id
  | succ i ih => intro h; exact ih fun h' => h (by rw [← Nat.add_assoc]; simp only [orb, h'])

/-- **What a successful run proves**, for `R = 2 K` rounds of the plain map and `B` binary digits: the first `K` rounds of the
machine do not halt, and neither do its first `2^(B+1)` steps. -/
theorem far_steps {K B : Nat} (h : PairBlocks.far par start0 (2 * K) B = true) :
    (∀ i, i ≤ K → orb i ≠ none) ∧ ∃ m c, 2 ^ (B + 1) ≤ m ∧ steps m init = some c := by
  obtain ⟨ha, n, J, u, v, ho, hB⟩ := PairBlocks.far_sound par start_dom h
  constructor
  · intro i hi
    cases hs : PairBlocks.orbit par start0 (2 * K) with
    | none => exact absurd hs (ha _ (Nat.le_refl _))
    | some s =>
      obtain ⟨J, u, v⟩ := s
      obtain ⟨_, ⟨_, k, a, b, hk, hk', _, _⟩ | ⟨_, k, a, hk, hk', _⟩⟩ := tie _ _ hs <;>
        exact orb_before (k - i) (by rw [show i + (k - i) = k by omega, hk']; simp)
  · rw [Nat.pow_succ]
    obtain ⟨hu, ⟨hv, k, i, j, _, hk, hi, hj⟩ | ⟨hv, k, i, _, hk, hi⟩⟩ := tie _ _ ho
    · obtain ⟨hv', m, _, hr⟩ := orb_reach k _ _ _ hk
      have := steps_big hv'.1 hr
      exact ⟨m, _, by omega, hr⟩
    · obtain ⟨hv', m, _, hr⟩ := orb_reach k _ _ _ hk
      have := steps_big hv'.1 hr
      refine ⟨m, _, ?_, hr⟩
      cases J <;> simp only [Bool.false_eq_true, ite_true, ite_false] at this <;> omega

end H159080
