import TM.PairCount

/-!
# Subtract the smaller number from the larger, triple the smaller

For machines with a pair of numbers `(x, y)` and a round that does one of two things: `(x, y)` becomes `(3x + c, y - x - d)`, or it
becomes `(3y + c, x - y - d)`, or the machine halts on a few lines `x - y = const`.  The constants, and which of the cases applies, may
depend on a tag that the round also changes (`Moves`).

Fix a sequence of moves and one halting line.  The starts with these moves that end there lie on one line, multiples of one step `(P, R)`
apart, so at most one of them falls into `P + R` sizes `x + y` in a row (`PairCount.step_count`).  One more move in front makes `(P, R)`
into `(P, P + 3R)` or `(P + 3R, P)`.  The sum of `1 / (P + R)` over all sequences of moves is at most `4 / (P + R) + 3 / (P + 2R)`
(`pot_step`).

`count`: if the machine halts on two lines with steps `(p, p)`, then at most `6 M / p + 2 · 2^k` of all pairs with `x + y` in
`[N, N + M)` halt within `k` rounds.
-/

namespace SubTripleCount

open PairCount

variable {T : Type}

abbrev G (T : Type) := T → Nat → Nat → Nat

/-- One move: where it applies, the next tag, the tripled number `x'` and the difference `y'`. -/
structure Move (T : Type) where
  A : T → Nat → Nat → Prop
  dec : ∀ F x y, Decidable (A F x y)
  tag : T → T
  x : T → Nat → Nat → Nat
  y : T → Nat → Nat → Nat

instance (m : Move T) (F : T) (x y : Nat) : Decidable (m.A F x y) := m.dec F x y

/-- `g` after the move. -/
def Move.pull (m : Move T) (g : G T) : G T := fun F a b => if m.A F a b then g (m.tag F) (m.x F a b) (m.y F a b) else 0

/-- Two moves that never apply together: `small` triples `x`, `large` triples `y`. -/
structure Moves (T : Type) where
  small : Move T
  large : Move T
  apart : ∀ F a b, small.A F a b → ¬ large.A F a b
  small_x : ∀ F a b a' b', small.A F a b → small.A F a' b' → (small.x F a b : Int) - small.x F a' b' = 3 * ((a : Int) - a')
  small_y : ∀ F a b a' b', small.A F a b → small.A F a' b' →
    (small.y F a b : Int) - small.y F a' b' = ((b : Int) - b') - ((a : Int) - a')
  large_x : ∀ F a b a' b', large.A F a b → large.A F a' b' → (large.x F a b : Int) - large.x F a' b' = 3 * ((b : Int) - b')
  large_y : ∀ F a b a' b', large.A F a b → large.A F a' b' →
    (large.y F a b : Int) - large.y F a' b' = ((a : Int) - a') - ((b : Int) - b')

variable (m : Moves T)

/-- `g` summed over all sequences of fewer than `k` moves. -/
def walks : Nat → G T → G T
  | 0, _ => fun _ _ _ => 0
  | k + 1, g => fun F a b => g F a b + (walks k (m.small.pull g) F a b + walks k (m.large.pull g) F a b)

theorem walks_front : ∀ (k : Nat) (g : G T) (F : T) (a b : Nat), walks m (k + 1) g F a b =
    g F a b + (m.small.pull (walks m k g) F a b + m.large.pull (walks m k g) F a b)
  | 0, g, F, a, b => by simp [walks, Move.pull]
  | k + 1, g, F, a, b => by
    show g F a b + (walks m (k + 1) (m.small.pull g) F a b + walks m (k + 1) (m.large.pull g) F a b) = _
    rw [walks_front k (m.small.pull g), walks_front k (m.large.pull g)]
    have e : ∀ (n : Move T) (h : G T), n.pull h F a b = if n.A F a b then h (n.tag F) (n.x F a b) (n.y F a b) else 0 := fun _ _ => rfl
    simp only [e, walks]
    split <;> split <;> omega

theorem walks_add : ∀ (k : Nat) (g h : G T) (F : T) (a b : Nat),
    walks m k (fun F a b => g F a b + h F a b) F a b = walks m k g F a b + walks m k h F a b
  | 0, _, _, _, _, _ => rfl
  | k + 1, g, h, F, a, b => by
    have e : ∀ n : Move T, n.pull (fun F a b => g F a b + h F a b) = fun F a b => n.pull g F a b + n.pull h F a b := fun n => by
      funext F a b; simp only [Move.pull]; split <;> rfl
    simp only [walks, e, walks_add k]; omega

/-! ## Each sequence of moves is a line -/

/-- Points a step `(P, R)` apart, with `P` prime to 3. -/
structure Ln (P R : Nat) (g : G T) : Prop where
  st : ∀ F, Step P R (g F)
  three : P % 3 ≠ 0

/-- A multiple of `P` that is divisible by 3. -/
theorem third {P : Nat} (h : P % 3 ≠ 0) {j x : Int} (e : 3 * x = j * P) : ∃ i, j = 3 * i ∧ x = i * P := by
  have d : (3 : Int) ∣ j := by
    have : (j * P) % 3 = 0 := by omega
    rw [Int.mul_emod] at this
    rcases (by omega : (P : Int) % 3 = 1 ∨ (P : Int) % 3 = 2) with p | p <;> rw [p] at this <;> omega
  obtain ⟨i, rfl⟩ := d
  exact ⟨i, rfl, by rw [Int.mul_assoc] at e; omega⟩

theorem ln_small {P R : Nat} {g : G T} (L : Ln P R g) : Ln P (P + 3 * R) (m.small.pull g) where
  st F := by
    refine ⟨(L.st F).pos, fun a b => ?_, fun a b a' b' h h' => ?_⟩
    · unfold Move.pull; split
      · exact (L.st _).le _ _
      · omega
    · unfold Move.pull at h h'
      split at h
      · split at h'
        · next h₁ h₂ =>
          obtain ⟨j, e₁, e₂⟩ := (L.st _).on _ _ _ _ h h'
          rw [m.small_x F a b a' b' h₁ h₂] at e₁
          rw [m.small_y F a b a' b' h₁ h₂] at e₂
          obtain ⟨i, rfl, e₃⟩ := third L.three e₁
          refine ⟨i, by omega, ?_⟩
          push_cast; rw [Int.mul_add, Int.mul_left_comm, ← Int.mul_assoc]; omega
        · omega
      · omega
  three := L.three

theorem ln_large {P R : Nat} {g : G T} (L : Ln P R g) : Ln (P + 3 * R) P (m.large.pull g) where
  st F := by
    refine ⟨by have := (L.st F).pos; omega, fun a b => ?_, fun a b a' b' h h' => ?_⟩
    · unfold Move.pull; split
      · exact (L.st _).le _ _
      · omega
    · unfold Move.pull at h h'
      split at h
      · split at h'
        · next h₁ h₂ =>
          obtain ⟨j, e₁, e₂⟩ := (L.st _).on _ _ _ _ h h'
          rw [m.large_x F a b a' b' h₁ h₂] at e₁
          rw [m.large_y F a b a' b' h₁ h₂] at e₂
          obtain ⟨i, rfl, e₃⟩ := third L.three e₁
          refine ⟨i, ?_, by omega⟩
          push_cast; rw [Int.mul_add, Int.mul_left_comm, ← Int.mul_assoc]; omega
        · omega
      · omega
  three := by have := L.three; omega

/-! ## The sum over all sequences of moves -/

/-- Bounds the sum of `1 / (P + R)` over all sequences of moves in front. -/
def pot (P R : Rat) : Rat := 4 * (P + R)⁻¹ + 3 * (P + 2 * R)⁻¹

theorem pot_nonneg {P R : Rat} (hP : 0 < P) (hR : 0 ≤ R) : 0 ≤ pot P R := by
  have h₁ : 0 < (P + R)⁻¹ := Rat.inv_pos.2 (by grind)
  have h₂ : 0 < (P + 2 * R)⁻¹ := Rat.inv_pos.2 (by grind)
  unfold pot; grind

theorem pot_step {P R : Rat} (hP : 0 < P) (hR : 0 ≤ R) : (P + R)⁻¹ + (pot P (P + 3 * R) + pot (P + 3 * R) P) ≤ pot P R := by
  have m₁ := inv_mix (P + R) (P + 2 * R) 1 (by grind) (by grind) (by decide)
  unfold pot
  rw [show P + (P + 3 * R) = P + R + 1 * (P + 2 * R) by grind, show P + 2 * (P + 3 * R) = 3 * (P + 2 * R) by grind,
    show P + 3 * R + P = P + R + 1 * (P + 2 * R) by grind, show P + 3 * R + 2 * P = 3 * (P + R) by grind, inv_scale 3, inv_scale 3]
  grind

theorem walks_total (k : Nat) (g : G T) (F : T) (N M : Nat) : total (walks m (k + 1) g F) N M =
    total (g F) N M + (total (walks m k (m.small.pull g) F) N M + total (walks m k (m.large.pull g) F) N M) := by
  rw [← total_add, ← total_add]; rfl

theorem walks_count (F : T) (N M : Nat) : ∀ (k P R : Nat) (g : G T), Ln P R g →
    ((total (walks m k g F) N M : Nat) : Rat) + 1 ≤ M * pot P R + ((2 ^ k : Nat) : Rat)
  | 0, P, R, g, L => by
    have hP : (0 : Rat) < P := by exact_mod_cast (L.st F).pos
    have h := Rat.mul_nonneg (Rat.natCast_nonneg (a := M)) (pot_nonneg hP (Rat.natCast_nonneg (a := R)))
    have : total (walks m 0 g F) N M = 0 := by simp [walks, total, row, TM.FairShare.S_const]
    rw [this]; simp only [Nat.pow_zero]; push_cast; grind
  | k + 1, P, R, g, L => by
    have hP : (0 : Rat) < P := by exact_mod_cast (L.st F).pos
    have i₁ := walks_count F N M k _ _ _ (ln_small m L)
    have i₂ := walks_count F N M k _ _ _ (ln_large m L)
    have l := step_count_rat (L.st F) N M
    have s := Rat.mul_le_mul_of_nonneg_left (pot_step hP (Rat.natCast_nonneg (a := R))) (Rat.natCast_nonneg (a := M))
    rw [walks_total, Nat.pow_succ]
    push_cast at i₁ i₂ l s ⊢
    grind

/-! ## Halting within `k` rounds -/

/-- 1 if the walk from `(a, b)` stops (`stop` is not 0) within `k` rounds. -/
def stops (stop : G T) : Nat → T → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, F, a, b =>
    if stop F a b ≠ 0 then 1
    else if m.small.A F a b then stops stop k (m.small.tag F) (m.small.x F a b) (m.small.y F a b)
    else if m.large.A F a b then stops stop k (m.large.tag F) (m.large.x F a b) (m.large.y F a b)
    else 0

theorem stops_le (stop : G T) : ∀ k F a b, stops m stop k F a b ≤ walks m k stop F a b
  | 0, _, _, _ => Nat.le_refl _
  | k + 1, F, a, b => by
    rw [walks_front, stops]
    split
    · omega
    split
    · next h =>
      have := stops_le stop k (m.small.tag F) (m.small.x F a b) (m.small.y F a b)
      rw [show m.small.pull (walks m k stop) F a b = _ from ite_eq_left h]; omega
    split
    · next h =>
      have := stops_le stop k (m.large.tag F) (m.large.x F a b) (m.large.y F a b)
      rw [show m.large.pull (walks m k stop) F a b = _ from ite_eq_left h]; omega
    · omega

/-- **The count.**  With two halting lines of step `(p, p)`, at most `6 M / p + 2 · 2^k` of all pairs with `N ≤ a + b < N + M` halt
within `k` rounds. -/
theorem count {p : Nat} {g h : G T} (Lg : Ln p p g) (Lh : Ln p p h) (F : T) (k N M : Nat) :
    p * total (stops m (fun F a b => g F a b + h F a b) k F) N M ≤ 6 * M + 2 * p * 2 ^ k := by
  have hP : (0 : Rat) < p := by exact_mod_cast (Lg.st F).pos
  have h₁ := walks_count m F N M k _ _ _ Lg
  have h₂ := walks_count m F N M k _ _ _ Lh
  have e : total (walks m k (fun F a b => g F a b + h F a b) F) N M = total (walks m k g F) N M + total (walks m k h F) N M := by
    rw [← total_add]; congr 1; funext a b; exact walks_add m k g h F a b
  have l := total_le (stops_le m (fun F a b => g F a b + h F a b) k F) N M
  have q : (p : Rat) * pot p p = 3 := by
    unfold pot
    rw [show (p : Rat) + p = 2 * p by grind, show (p : Rat) + 2 * p = 3 * p by grind, inv_scale 2, inv_scale 3]
    have : (p : Rat) * (p : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    grind
  rw [e] at l
  have l' : ((total (stops m (fun F a b => g F a b + h F a b) k F) N M : Nat) : Rat) ≤
      (total (walks m k g F) N M : Nat) + (total (walks m k h F) N M : Nat) := by exact_mod_cast l
  have s : ((total (stops m (fun F a b => g F a b + h F a b) k F) N M : Nat) : Rat) ≤ 2 * (M * pot p p) + 2 * ((2 ^ k : Nat) : Rat) := by
    grind
  have s' := Rat.mul_le_mul_of_nonneg_left s (Rat.le_of_lt hP)
  have : ((p * total (stops m (fun F a b => g F a b + h F a b) k F) N M : Nat) : Rat) ≤ ((6 * M + 2 * p * 2 ^ k : Nat) : Rat) := by
    have e' : (p : Rat) * (2 * (M * pot p p) + 2 * ((2 ^ k : Nat) : Rat)) = 2 * M * (p * pot p p) + 2 * p * ((2 ^ k : Nat) : Rat) := by
      grind
    rw [e', q] at s'
    push_cast at s' ⊢
    grind
  exact_mod_cast this

/-! ## The map of 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD and 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE

Tags `p` = false and `q` = true; the constants are those of `next` in `Macro.lean` of the first machine.  The second machine has the same
rounds with the two numbers exchanged. -/

def twin : Moves Bool where
  small := ⟨fun _ u v => u < v, fun _ _ _ => inferInstanceAs (Decidable (_ < _)), id, fun F u _ => 3 * u + (if F then 3 else 2),
    fun _ u v => v - u - 1⟩
  large := ⟨fun _ u v => v + 2 ≤ u, fun _ _ _ => inferInstanceAs (Decidable (_ ≤ _)), not, fun F _ v => 3 * v + (if F then 5 else 3),
    fun _ u v => u - v - 2⟩
  apart F a b h := by simp only at h ⊢; omega
  small_x F a b a' b' _ _ := by simp only; omega
  small_y F a b a' b' h h' := by simp only at h h' ⊢; omega
  large_x F a b a' b' _ _ := by simp only; omega
  large_y F a b a' b' h h' := by simp only at h h' ⊢; omega

/-- The line `u = v + d`; the rounds halt for `d = 0` and `d = 1`. -/
def diag (d : Nat) : G Bool := fun _ u v => if u = v + d then 1 else 0

theorem ln_diag (d : Nat) : Ln 1 1 (diag d) where
  st F := ⟨by decide, fun a b => by unfold diag; split <;> omega, fun a b a' b' h h' => by
    unfold diag at h h'; split at h <;> split at h' <;> first | omega | exact ⟨(a : Int) - a', by omega, by omega⟩⟩
  three := by decide

/-- 1 if the rounds from `(u, v)` halt within `k` rounds. -/
def halts : Nat → Bool → Nat → Nat → Nat := stops twin fun F u v => diag 0 F u v + diag 1 F u v

theorem halts_succ (k : Nat) (F : Bool) (u v : Nat) : halts (k + 1) F u v =
    if u = v ∨ u = v + 1 then 1
    else if u < v then halts k F (3 * u + (if F then 3 else 2)) (v - u - 1)
    else halts k (!F) (3 * v + (if F then 5 else 3)) (u - v - 2) := by
  unfold halts
  rw [stops]
  by_cases h : u = v ∨ u = v + 1
  · rw [ite_eq_left h, ite_eq_left (by unfold diag; split <;> split <;> omega)]
  · rw [ite_eq_right h, ite_eq_right (by unfold diag; split <;> split <;> omega)]
    by_cases h' : u < v
    · rw [ite_eq_left h', ite_eq_left (show twin.small.A F u v from h')]; rfl
    · rw [ite_eq_right h', ite_eq_right (show ¬ twin.small.A F u v from h'),
        ite_eq_left (show twin.large.A F u v from (by omega : v + 2 ≤ u))]; rfl

/-- **Few pairs halt.**  Of all pairs with `u + v` in `[N, N + 2^k)`, at most `8 · 2^k` halt within `k` rounds. -/
theorem twin_rare (F : Bool) (k N : Nat) : total (halts k F) N (2 ^ k) ≤ 8 * 2 ^ k := by
  have := count twin (ln_diag 0) (ln_diag 1) F k N (2 ^ k)
  unfold halts; omega

#print axioms count
#print axioms twin_rare

end SubTripleCount
