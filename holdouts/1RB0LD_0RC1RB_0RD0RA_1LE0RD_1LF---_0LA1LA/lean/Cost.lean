import RoundsTM

/-!
# BMO problem 8: the round map with exact step counts

`RoundsTM.lean` proves that every round of the round map `rnext` is a run of the machine, without counting its
steps.  Every piece of a round (`RoundRules.lean`) has an exact step count, and they add up to closed forms:

* one turn of the inner loop with `k` words `111` on the right takes `8k + 7` steps (`inner1C`), so `j` turns from
  `k` take `8kj + 4j² + 3j` (`innerC`);
* a round with `2x ≤ c` takes 28 steps for `x = 0` and `4j² + 14j + 38` for `x = j + 1`;
* the other rounds, with `h = c / 2`, take `4h² + 3h + 8h + 34` (`c` even) or `4h² + 3h + 8h + 58` (`c` odd).

That is `rcost` (`round_cost`).  `go` runs the round map from `(4, 11)` and adds up the counts; `runs_of_go` turns
the total into a run of the machine from blank tape (233 steps to `Pc 4 0 11`).  Kernel only; the long runs are in
`Long.lean`.
-/

set_option autoImplicit false

namespace H12891

open TM

/-! ## Exact counts of the pieces -/

theorem inner1C (b k c : Nat) : steps (8 * k + 7) (Pc (b + 2) k (c + 2)) = some (Pc (b + 1) (k + 1) c) := by
  cases k with
  | zero => exact inner0 b c
  | succ k =>
    have h := innerS b c k
    rw [show 8 * k + 15 = 8 * (k + 1) + 7 by omega] at h
    refine (show steps (8 * (k + 1) + 7) (Pc (b + 2) (k + 1) (c + 2)) = _ from h).trans (congrArg some ?_)
    simp only [Pc, rep_succ, app_cons, app_nil, t3_comm]

theorem innerC (j b k c : Nat) :
    steps (8 * k * j + 4 * j * j + 3 * j) (Pc (b + 1 + j) k (c + 2 * j)) = some (Pc (b + 1) (k + j) c) := by
  induction j generalizing k c with
  | zero => rfl
  | succ j ih =>
    have h₁ := inner1C (b + j) k (c + 2 * j)
    rw [show b + j + 2 = b + 1 + (j + 1) by omega, show c + 2 * j + 2 = c + 2 * (j + 1) by omega] at h₁
    have h₂ := ih (k + 1) c
    rw [show b + 1 + j = b + j + 1 by omega, show k + 1 + j = k + (j + 1) by omega] at h₂
    refine steps_congr trans ?_ (steps_seq trans h₁ h₂)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

theorem oneC (k c : Nat) : steps (11 * k + 38) (Pc 1 k (c + 2)) = some (Pc (3 * k + 6) 0 (c + 2)) := by
  cases k with
  | zero => exact one0 c
  | succ k =>
    have h := oneS c k
    rw [show 11 * k + 49 = 11 * (k + 1) + 38 by omega] at h
    refine (show steps (11 * (k + 1) + 38) (Pc 1 (k + 1) (c + 2)) = _ from h).trans (congrArg some ?_)
    simp only [Pc]
    rw [rep3, show 3 * (k + 1) + 6 = (3 * k + 8) + 1 by omega, rep_succ, app_cons, app_nil, rep_add]
    rfl

theorem evenC (b k : Nat) : steps (8 * k + 34) (Pc (b + 2) k 0) = some (Pc b 0 (3 * k + 5)) := by
  cases k with
  | zero => exact e00 b
  | succ k =>
    have h := e0S b k
    rw [show 8 * k + 42 = 8 * (k + 1) + 34 by omega] at h
    refine (show steps (8 * (k + 1) + 34) (Pc (b + 2) (k + 1) 0) = _ from h).trans (congrArg some ?_)
    simp only [Pc]
    rw [t3_comm, t3_comm, t3_comm, rep3, show 3 * (k + 1) + 5 = 3 * k + 8 by omega]
    rfl

theorem oddC (b k : Nat) : steps (8 * k + 58) (Pc (b + 2) k 1) = some (Pc b 0 (3 * k + 8)) := by
  cases k with
  | zero => exact e10 b
  | succ k =>
    have h := e1S b k
    rw [show 8 * k + 66 = 8 * (k + 1) + 58 by omega] at h
    refine (show steps (8 * (k + 1) + 58) (Pc (b + 2) (k + 1) 1) = _ from h).trans (congrArg some ?_)
    simp only [Pc]
    rw [t3_comm, t3_comm, t3_comm, t3_comm, t3_comm, t3_comm, rep3, show 3 * (k + 1) + 8 = 3 * k + 11 by omega]
    rfl

/-! ## The count of a round -/

/-- The number of steps of the round from `Pc x 0 c` (when it does not halt). -/
def rcost (x c : Nat) : Nat :=
  if 2 * x ≤ c then (if x = 0 then 28 else 4 * (x - 1) * (x - 1) + 14 * (x - 1) + 38)
  else if c % 2 = 0 then 4 * (c / 2) * (c / 2) + 11 * (c / 2) + 34
  else 4 * (c / 2) * (c / 2) + 11 * (c / 2) + 58

theorem round_cost (x c : Nat) (q : Nat × Nat) (h : rnext x c = some q) :
    steps (rcost x c) (Pc x 0 c) = some (Pc q.1 0 q.2) := by
  unfold rnext at h
  unfold rcost
  by_cases h₁ : 2 * x ≤ c
  · simp only [h₁, ↓reduceIte, Option.some.injEq] at h ⊢
    subst h
    cases x with
    | zero => exact (zero0 c).trans (by rw [show c + 2 - 2 * 0 = c + 2 by omega]; rfl)
    | succ j =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 + 2 * j := ⟨c - 2 - 2 * j, by omega⟩
      have hi := innerC j 0 0 (d + 2)
      rw [show 0 + 1 + j = j + 1 by omega, show 0 + 1 = 1 by rfl, show 0 + j = j by omega] at hi
      have ho := oneC j d
      rw [show 3 * (j + 1) + 3 = 3 * j + 6 by omega, show d + 2 + 2 * j + 2 - 2 * (j + 1) = d + 2 by omega]
      refine steps_congr trans ?_ (steps_seq trans hi ho)
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]; omega
  simp only [h₁, ↓reduceIte] at h ⊢
  by_cases h₂ : c + 2 = 2 * x ∨ c + 1 = 2 * x
  · simp only [h₂, ↓reduceIte] at h; cases h
  simp only [h₂, ↓reduceIte] at h
  obtain ⟨b, rfl⟩ : ∃ b, x = b + c / 2 + 2 := ⟨x - c / 2 - 2, by omega⟩
  by_cases h₃ : c % 2 = 0
  · simp only [h₃, ↓reduceIte, Option.some.injEq] at h ⊢
    subst h
    have hi := innerC (c / 2) (b + 1) 0 0
    rw [show b + 1 + 1 + c / 2 = b + c / 2 + 2 by omega, show 0 + 2 * (c / 2) = c by omega,
      show 0 + c / 2 = c / 2 by omega] at hi
    have he := evenC b (c / 2)
    refine steps_congr trans ?_ ((steps_seq trans hi he).trans ?_)
    · simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]; omega
    · congr 1; simp only [Pc]; congr 2; omega
  · simp only [h₃, ↓reduceIte, Option.some.injEq] at h ⊢
    subst h
    have hi := innerC (c / 2) (b + 1) 0 1
    rw [show b + 1 + 1 + c / 2 = b + c / 2 + 2 by omega, show 1 + 2 * (c / 2) = c by omega,
      show 0 + c / 2 = c / 2 by omega] at hi
    have he := oddC b (c / 2)
    refine steps_congr trans ?_ ((steps_seq trans hi he).trans ?_)
    · simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]; omega
    · congr 1; simp only [Pc]; congr 2; omega

/-! ## Adding up the rounds -/

/-- `k` rounds from `(x, c)`, adding the counts to `T`; `0` if a round halts. -/
def go : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, T => T
  | k + 1, x, c, T =>
    if 2 * x ≤ c then go k (3 * x + 3) (c + 2 - 2 * x) (T + rcost x c)
    else if c + 2 = 2 * x ∨ c + 1 = 2 * x then 0
    else if c % 2 = 0 then go k (x - c / 2 - 2) (3 * (c / 2) + 5) (T + rcost x c)
    else go k (x - c / 2 - 2) (3 * (c / 2) + 8) (T + rcost x c)

theorem go_succ (k x c T : Nat) :
    go (k + 1) x c T = match rnext x c with
      | some q => go k q.1 q.2 (T + rcost x c)
      | none => 0 := by
  rw [go]
  unfold rnext
  by_cases h₁ : 2 * x ≤ c
  · simp only [h₁, ↓reduceIte]
  simp only [h₁, ↓reduceIte]
  by_cases h₂ : c + 2 = 2 * x ∨ c + 1 = 2 * x
  · simp only [h₂, ↓reduceIte]
  simp only [h₂, ↓reduceIte]
  by_cases h₃ : c % 2 = 0 <;> simp only [h₃, ↓reduceIte]

theorem go_sound : ∀ k x c T, 0 < go k x c T → ∃ n d, go k x c T = T + n ∧ steps n (Pc x 0 c) = some d := by
  intro k
  induction k with
  | zero => intro x c T _; exact ⟨0, _, rfl, rfl⟩
  | succ k ih =>
    intro x c T h
    rw [go_succ] at h ⊢
    cases e : rnext x c with
    | none => rw [e] at h; simp only at h; omega
    | some q =>
      rw [e] at h
      simp only at h ⊢
      obtain ⟨n, d, hn, hs⟩ := ih q.1 q.2 _ h
      exact ⟨rcost x c + n, d, by rw [hn]; omega, steps_seq trans (round_cost x c q e) hs⟩

/-- If `k` rounds from blank tape add up to at least `B` steps, the machine runs `B` steps without halting. -/
theorem runs_of_go {k B : Nat} (h : decide (B ≤ go k 4 11 233) = true) : ∃ d, steps B init = some d := by
  simp only [decide_eq_true_eq] at h
  rcases Nat.eq_zero_or_pos (go k 4 11 233) with h0 | hp
  · exact ⟨init, by rw [show B = 0 by omega]; rfl⟩
  obtain ⟨n, d, hn, hs⟩ := go_sound k 4 11 233 hp
  have h2 := steps_seq trans init_start hs
  obtain ⟨e, he⟩ : ∃ e, 233 + n = B + e := ⟨233 + n - B, by omega⟩
  rw [he] at h2
  exact steps_le trans h2

set_option maxRecDepth 100000 in
/-- Check: 100 rounds pass 900,000 steps (kernel). -/
theorem no_halt_kernel : ∃ d, steps 900000 init = some d := runs_of_go (k := 100) (by decide)

end H12891
