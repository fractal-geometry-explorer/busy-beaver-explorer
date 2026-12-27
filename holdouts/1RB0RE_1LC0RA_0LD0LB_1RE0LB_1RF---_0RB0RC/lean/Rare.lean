import Halt
import TM.FairShare

/-!
# How rarely the walk falls back

At a tail `Q` the walk has one number `n` (`Qn n`).  A round is a push, `n -> n / 2 - c`, or a continue with the `P` event after it,
`n -> 5 (n / 2) + c`; the parity of `n` decides (`round_spec`).  Over `2^K` values of `n` in a row the parities of `K` rounds are
exact coin flips, and a number that is multiplied by 5/2 or 1/2 with equal chance falls by a large factor only rarely.
`rare`: among any `2^K` numbers in a row from `40000 v^3` on, at most one in `v` leaves the map within `K` rounds.

The proof carries a weight `W / U` with `W^3 n ≥ 5000 U^3`.  A push costs a factor 1.261, whose cube is above 2, and a continue
gains a factor 0.738, whose cube is above 2/5; the two add up to 1.999 < 2.  What is left over pays for the other way to leave
the map, a segment used up.
-/

namespace H98520.Rare

open TM
open TM.FairShare (S_mul S_congr)

/-- The tail `Q` with the number `n`. -/
def Qn (n : Nat) : Tail := .Q (n % 2 == 1) (n / 2 - 1)

/-- One round from a tail `Q`. -/
def rd (s : H98520.S) : Option H98520.S :=
  (next s).bind fun s' => match s'.t with
    | .P _ => next s'
    | .Q _ _ => some s'

/-- The companion after an event. -/
def cmp (a b : Nat) : Nat × Nat := if a = 0 then (2 * b - 4, 2) else if a = 2 then (2 * b - 2, 3) else (a - 4, b + 2)

theorem cmp_even (a b : Nat) (ha : a % 2 = 0) : (cmp a b).1 % 2 = 0 := by
  unfold cmp; split
  · simp only; omega
  · split <;> simp only <;> omega

theorem comp_eq (X y a b : Nat) (ha : a % 2 = 0) (hX : 4 ≤ X) :
    ∃ X' y', X ≤ X' + 4 ∧ comp X y a b = some (X', y', (cmp a b).1, (cmp a b).2) := by
  match a, ha with
  | 0, _ => exact ⟨X - 4, y + 2, by omega, by simp [comp, cmp, hX]⟩
  | 2, _ => exact ⟨X - 4, y + 2, by omega, by simp [comp, cmp, hX]⟩
  | a + 4, _ => exact ⟨X, y, by omega, by simp [comp, cmp]⟩

/-- What the `P` event takes off `c + 1`. -/
def off (a : Nat) : Nat := if a = 0 then 0 else if a = 2 then 2 else 1

theorem off_le (a : Nat) : off a ≤ 2 := by unfold off; split <;> (try split) <;> omega

theorem next_P (X y a b c : Nat) (ha : a % 2 = 0) (hX : 4 ≤ X) (hc : 4 ≤ c) : ∃ X' y', X ≤ X' + 4 ∧
    next ⟨X, y, a, b, .P c⟩ = some ⟨X', y', (cmp a b).1, (cmp a b).2, Qn (c + 1 - off a)⟩ := by
  obtain ⟨X', y', h, e⟩ := comp_eq X y a b ha hX
  refine ⟨X', y', h, ?_⟩
  have hc' : ¬ c < 3 := by omega
  by_cases h0 : a = 0
  · subst h0
    simp only [next, e, hc', kind, off, Qn, ite_true, ite_false, Option.some.injEq, S.mk.injEq, Tail.Q.injEq, true_and, Nat.sub_zero]
    refine ⟨?_, by omega⟩
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
  · by_cases h2 : a = 2
    · subst h2
      simp only [next, e, hc', kind, off, Qn, ite_true, ite_false, Option.some.injEq, S.mk.injEq, Tail.Q.injEq, true_and,
        Nat.reduceEqDiff]
      refine ⟨?_, by omega⟩
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
    · simp only [next, e, hc', kind, off, Qn, h0, h2, ite_false, Option.some.injEq, S.mk.injEq, Tail.Q.injEq, true_and,
        Nat.add_sub_cancel]
      omega

/-- The parity of `n` that makes a round a continue. -/
def go (a : Nat) : Nat := if a = 0 then 0 else 1
/-- What a continue adds to `5 (n / 2)`, and what a push takes off `n / 2`. -/
def up (a b : Nat) : Nat := (if a = 0 ∨ a = 2 then 5 else 7) - off (cmp a b).1
def dn (a : Nat) : Nat := if a = 0 then 3 else 4

theorem up_ge (a b : Nat) : 3 ≤ up a b := by unfold up; have := off_le (cmp a b).1; split <;> omega

theorem rd_go (X y a b m : Nat) (ha : a % 2 = 0) (hX : 8 ≤ X) (hm : 10 ≤ m) : ∃ X' y', X ≤ X' + 8 ∧
    rd ⟨X, y, a, b, Qn (2 * m + go a)⟩ =
      some ⟨X', y', (cmp (cmp a b).1 (cmp a b).2).1, (cmp (cmp a b).1 (cmp a b).2).2, Qn (5 * m + up a b)⟩ := by
  obtain ⟨X₁, y₁, h₁, e₁⟩ := comp_eq X y a b ha (by omega)
  have key : ∃ c, 4 ≤ c ∧ c + 1 - off (cmp a b).1 = 5 * m + up a b ∧
      next ⟨X, y, a, b, Qn (2 * m + go a)⟩ = some ⟨X₁, y₁, (cmp a b).1, (cmp a b).2, .P c⟩ := by
    have ho := off_le (cmp a b).1
    have hk : ¬ (2 * m + go a) / 2 - 1 < 2 := by unfold go; split <;> omega
    by_cases h0 : a = 0
    · subst h0
      refine ⟨5 * (m - 1) + 9, by omega, by simp only [up, true_or, ite_true]; omega, ?_⟩
      have hk' : (2 * m + 0) / 2 - 1 = m - 1 := by omega
      have hp : (2 * m + 0) % 2 = 0 := by omega
      simp [next, Qn, e₁, kind, go, show ¬ m - 1 < 2 by omega]
    · by_cases h2 : a = 2
      · subst h2
        refine ⟨5 * (m - 1) + 9, by omega, by simp only [up, or_true, ite_true]; omega, ?_⟩
        simp [next, Qn, e₁, kind, go, show ¬ m - 1 < 2 by omega, show (2 * m + 1) / 2 = m by omega]
      · refine ⟨5 * (m - 1) + 11, by omega, by simp only [up, h0, h2, or_self, ite_false]; omega, ?_⟩
        simp [next, Qn, e₁, kind, go, h0, h2, show ¬ m - 1 < 2 by omega, show (2 * m + 1) / 2 = m by omega]
  obtain ⟨c, hc, hu, e⟩ := key
  obtain ⟨X₂, y₂, h₂, e₂⟩ := next_P X₁ y₁ (cmp a b).1 (cmp a b).2 c (cmp_even a b ha) (by omega) hc
  refine ⟨X₂, y₂, by omega, ?_⟩
  rw [← hu, ← e₂]
  simp only [rd, e, Option.bind_some]

theorem rd_push (X y a b m : Nat) (ha : a % 2 = 0) (hX : 8 ≤ X) (hm : 10 ≤ m) : ∃ X', 4 * m ≤ X' + 14 ∧
    rd ⟨X, y, a, b, Qn (2 * m + (1 - go a))⟩ = some ⟨X', 8, 0, 3, Qn (m - dn a)⟩ := by
  obtain ⟨X₁, y₁, h₁, e₁⟩ := comp_eq X y a b ha (by omega)
  obtain ⟨m, rfl⟩ : ∃ i, m = i + 10 := ⟨m - 10, by omega⟩
  have pr : ∀ d, (d = 3 ∨ d = 4) → (((m + 9) % 2 == if d = 3 then 1 else 0) = ((m + 10 - d) % 2 == 1)) := by
    intro d hd
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; rcases hd with rfl | rfl <;> simp <;> omega
  by_cases h0 : a = 0
  · subst h0
    refine ⟨4 * (m + 9) - 6, by omega, ?_⟩
    have p := pr 3 (.inl rfl)
    simp only [ite_true] at p
    simp [rd, next, Qn, e₁, kind, go, dn, show (2 * (m + 10) + 1) / 2 - 1 = m + 9 by omega, show ¬ m + 9 < 4 by omega, p]
    omega
  · have p := pr 4 (.inr rfl)
    simp only [Nat.reduceEqDiff, ite_false] at p
    by_cases h2 : a = 2
    · subst h2
      refine ⟨4 * (m + 9) - 10, by omega, ?_⟩
      simp [rd, next, Qn, e₁, kind, go, dn, show ¬ m + 9 < 5 by omega, p]
      omega
    · refine ⟨4 * (m + 9) - 8, by omega, ?_⟩
      simp [rd, next, Qn, e₁, kind, go, dn, h0, h2, show ¬ m + 9 < 5 by omega, p]
      omega

/-- 1 if the walk leaves the map within `K` rounds, else 0. -/
def leaves : Nat → H98520.S → Nat
  | 0, _ => 0
  | K + 1, s => match rd s with
    | none => 1
    | some s' => leaves K s'

theorem leaves_le : ∀ K s, leaves K s ≤ 1
  | 0, _ => by simp [leaves]
  | K + 1, s => by
    simp only [leaves]; split
    · exact Nat.le_refl _
    · exact leaves_le K _

/-! ## The weights -/

theorem cube_mono {a b : Nat} (h : b ^ 3 ≤ a ^ 3) : b ≤ a :=
  Nat.le_of_not_lt fun hn => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hn (by decide)) h)

theorem w_go {W U β β' : Nat} (h : 5000 * U ^ 3 ≤ W ^ 3 * β) (hβ : 5000 ≤ β) (hb : 5 * (β / 2) + 3 ≤ β') :
    5000 * (1000 * U) ^ 3 ≤ (738 * W) ^ 3 * β' := by
  have h₁ : 1000000000 * β ≤ 401947272 * β' := by omega
  have h₂ := Nat.mul_le_mul_left (W ^ 3) h₁
  have h₃ := Nat.mul_le_mul_left 1000000000 h
  rw [Nat.mul_pow, Nat.mul_pow]
  grind

theorem w_push {W U β β' : Nat} (h : 5000 * U ^ 3 ≤ W ^ 3 * β) (hβ : 5000 ≤ β) (hb : β / 2 ≤ β' + 4) :
    5000 * (1000 * U) ^ 3 ≤ (1261 * W) ^ 3 * β' := by
  have h₁ : 1000000000 * β ≤ 2005142581 * β' := by omega
  have h₂ := Nat.mul_le_mul_left (W ^ 3) h₁
  have h₃ := Nat.mul_le_mul_left 1000000000 h
  rw [Nat.mul_pow, Nat.mul_pow]
  grind

/-- The new segment after a push lasts so long that a thousandth of the weight pays for it. -/
theorem w_new {W U β : Nat} (h : 5000 * U ^ 3 ≤ W ^ 3 * β) (hβ : 5000 ≤ β) : 1000 * U ≤ W * 2 ^ (β / 5) := by
  refine cube_mono ?_
  generalize hm : β / 5 = m
  have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have h2 : (m + 1) * ((m + 1) * (m + 1)) ≤ 2 ^ m * (2 ^ m * 2 ^ m) := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
  have h3 : 200000 * β ≤ (m + 1) * ((m + 1) * (m + 1)) := by
    have a : 1000 * 1000 ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
    have b := Nat.mul_le_mul_left (m + 1) a
    omega
  have h4 := Nat.mul_le_mul_left (W ^ 3) (Nat.le_trans h3 h2)
  rw [Nat.mul_pow, Nat.mul_pow, show (2 ^ m) ^ 3 = 2 ^ m * (2 ^ m * 2 ^ m) by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]]
  generalize W ^ 3 * (2 ^ m * (2 ^ m * 2 ^ m)) = Z at *
  have h5 : W ^ 3 * (200000 * β) = 200000 * (W ^ 3 * β) := by grind
  rw [h5] at h4
  generalize W ^ 3 * β = V at *
  generalize U ^ 3 = V' at *
  omega

theorem S_le {g : Nat → Nat} (h : ∀ t, g t ≤ 1) : ∀ n, FairShare.S n g ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by have := S_le h n; have := h n; simp only [FairShare.S]; omega

/-- **The count.** -/
theorem bound : ∀ (K a b α β : Nat) (X y : Nat → Nat) (U W E m : Nat), a % 2 = 0 → α % 2 = 1 → (∀ t, 8 * m ≤ X t) →
    U ≤ E * 2 ^ m → 5000 * U ^ 3 ≤ W ^ 3 * β →
    FairShare.S (2 ^ K) (fun t => leaves K ⟨X t, y t, a, b, Qn (α * t + β)⟩) * U ≤ 2 ^ K * (W + E)
  | 0, a, b, α, β, X, y, U, W, E, m, _, _, _, _, _ => by simp [FairShare.S, leaves]
  | K + 1, a, b, α, β, X, y, U, W, E, m, ha, hα, hX, hE, hW => by
    have triv : U ≤ W + E → FairShare.S (2 ^ (K + 1)) (fun t => leaves (K + 1) ⟨X t, y t, a, b, Qn (α * t + β)⟩) * U ≤
        2 ^ (K + 1) * (W + E) := fun h => Nat.mul_le_mul (S_le (fun t => leaves_le _ _) _) h
    by_cases hβ : β < 5000
    · refine triv (Nat.le_trans (cube_mono ?_) (Nat.le_add_right W E))
      have := Nat.mul_le_mul_left (W ^ 3) (Nat.le_of_lt hβ)
      omega
    match m, hX, hE with
    | 0, _, hE => exact triv (by rw [Nat.pow_zero, Nat.mul_one] at hE; omega)
    | m + 1, hX, hE =>
    have hβ : 5000 ≤ β := by omega
    -- the continues: start `c`, an odd or even number as `go a` says
    have cgo : ∀ c, c < 2 → (α * c + β) % 2 = go a →
        FairShare.S (2 ^ K) (fun u => leaves (K + 1) ⟨X (2 * u + c), y (2 * u + c), a, b, Qn (α * (2 * u + c) + β)⟩) * (1000 * U) ≤
          2 ^ K * (738 * W + 2000 * E) := by
      intro c hc hr
      have hd : β / 2 ≤ (α * c + β) / 2 := Nat.div_le_div_right (Nat.le_add_left _ _)
      have hm := fun u => rd_go (X (2 * u + c)) (y (2 * u + c)) a b (α * u + (α * c + β) / 2) ha
        (by have := hX (2 * u + c); omega) (by omega)
      obtain ⟨X₁, hm⟩ := Classical.skolem.mp hm
      obtain ⟨y₁, hm⟩ := Classical.skolem.mp hm
      have e : ∀ u, leaves (K + 1) ⟨X (2 * u + c), y (2 * u + c), a, b, Qn (α * (2 * u + c) + β)⟩ =
          leaves K ⟨X₁ u, y₁ u, (cmp (cmp a b).1 (cmp a b).2).1, (cmp (cmp a b).1 (cmp a b).2).2,
            Qn (5 * α * u + (5 * ((α * c + β) / 2) + up a b))⟩ := by
        intro u
        have h := (hm u).2
        have e₁ : α * (2 * u + c) + β = 2 * (α * u + (α * c + β) / 2) + go a := by
          have : α * (2 * u + c) = 2 * (α * u) + α * c := by grind
          omega
        rw [e₁, leaves, h]; simp only
        congr 3
        grind
      rw [S_congr e]
      have hu := up_ge a b
      refine bound K _ _ _ _ _ _ _ _ (2000 * E) m (cmp_even _ _ (cmp_even _ _ ha)) (by omega) ?_ ?_ (w_go hW hβ (by omega))
      · intro u
        have := (hm u).1
        have := hX (2 * u + c); omega
      · rw [Nat.pow_succ] at hE
        have : E * (2 ^ m * 2) = 2 * (E * 2 ^ m) := by grind
        rw [this] at hE
        have : 2000 * E * 2 ^ m = 2000 * (E * 2 ^ m) := by grind
        rw [this]; omega
    have cpush : ∀ c, c < 2 → (α * c + β) % 2 = 1 - go a →
        FairShare.S (2 ^ K) (fun u => leaves (K + 1) ⟨X (2 * u + c), y (2 * u + c), a, b, Qn (α * (2 * u + c) + β)⟩) * (1000 * U) ≤
          2 ^ K * (1261 * W + W) := by
      intro c hc hr
      have hd : β / 2 ≤ (α * c + β) / 2 := Nat.div_le_div_right (Nat.le_add_left _ _)
      have hdn : dn a ≤ 4 := by unfold dn; split <;> omega
      have hm := fun u => rd_push (X (2 * u + c)) (y (2 * u + c)) a b (α * u + (α * c + β) / 2) ha
        (by have := hX (2 * u + c); omega) (by omega)
      obtain ⟨X₁, hm⟩ := Classical.skolem.mp hm
      have e : ∀ u, leaves (K + 1) ⟨X (2 * u + c), y (2 * u + c), a, b, Qn (α * (2 * u + c) + β)⟩ =
          leaves K ⟨X₁ u, 8, 0, 3, Qn (α * u + ((α * c + β) / 2 - dn a))⟩ := by
        intro u
        have h := (hm u).2
        have e₁ : α * (2 * u + c) + β = 2 * (α * u + (α * c + β) / 2) + (1 - go a) := by
          have : α * (2 * u + c) = 2 * (α * u) + α * c := by grind
          omega
        rw [e₁, leaves, h]; simp only
        congr 3
        omega
      rw [S_congr e]
      refine bound K 0 3 α _ X₁ (fun _ => 8) _ _ W (β / 5) rfl hα ?_ (w_new hW hβ) (w_push hW hβ (by omega))
      intro u
      have := (hm u).1
      omega
    have hg : go a = 0 ∨ go a = 1 := by unfold go; split <;> simp
    have par : ∃ c d, FairShare.S (2 ^ (K + 1)) (fun t => leaves (K + 1) ⟨X t, y t, a, b, Qn (α * t + β)⟩) =
        FairShare.S (2 ^ K) (fun u => leaves (K + 1) ⟨X (2 * u + c), y (2 * u + c), a, b, Qn (α * (2 * u + c) + β)⟩) +
        FairShare.S (2 ^ K) (fun u => leaves (K + 1) ⟨X (2 * u + d), y (2 * u + d), a, b, Qn (α * (2 * u + d) + β)⟩) ∧ c < 2 ∧ d < 2 ∧
        (α * c + β) % 2 = go a ∧ (α * d + β) % 2 = 1 - go a := by
      have sp : FairShare.S (2 ^ (K + 1)) (fun t => leaves (K + 1) ⟨X t, y t, a, b, Qn (α * t + β)⟩) =
          FairShare.S (2 ^ K) (fun u => leaves (K + 1) ⟨X (2 * u + 0), y (2 * u + 0), a, b, Qn (α * (2 * u + 0) + β)⟩) +
          FairShare.S (2 ^ K) (fun u => leaves (K + 1) ⟨X (2 * u + 1), y (2 * u + 1), a, b, Qn (α * (2 * u + 1) + β)⟩) := by
        rw [Nat.pow_succ, Nat.mul_comm, S_mul]
        show 0 + _ + _ = _
        rw [Nat.zero_add]
      by_cases hc : β % 2 = go a
      · exact ⟨0, 1, sp, by omega, by omega, by omega, by omega⟩
      · exact ⟨1, 0, by rw [sp, Nat.add_comm], by omega, by omega, by omega, by omega⟩
    obtain ⟨c, d, e, hc, hd, h₁, h₂⟩ := par
    have g₁ := cgo c hc h₁
    have g₂ := cpush d hd h₂
    rw [e]
    generalize FairShare.S (2 ^ K) _ = A at g₁ ⊢
    generalize FairShare.S (2 ^ K) _ = B at g₂ ⊢
    refine Nat.le_of_mul_le_mul_left (c := 1000) ?_ (by decide)
    rw [Nat.pow_succ]
    generalize 2 ^ K = N at *
    grind

/-- **Rare.**  Take a state right after a push, with a segment as long as its number.  Among any `2^K` numbers in a row from
`40000 v^3` on, at most one in `v` leaves the map within `K` rounds. -/
theorem rare (v K β : Nat) (X y : Nat → Nat) (hv : 1 ≤ v) (hβ : 40000 * v ^ 3 ≤ β) (hX : ∀ t, β ≤ X t) :
    v * FairShare.S (2 ^ K) (fun t => leaves K ⟨X t, y t, 0, 3, Qn (t + β)⟩) ≤ 2 ^ K := by
  have h := bound K 0 3 1 β X y (2 * v) 1 1 (β / 8) rfl rfl (fun t => by have := hX t; omega) (by
    have h₁ : β / 8 < 2 ^ (β / 8) := Nat.lt_two_pow_self
    have h₂ : v ^ 1 ≤ v ^ 3 := Nat.pow_le_pow_right hv (by decide)
    rw [Nat.pow_one] at h₂
    omega) (by rw [Nat.mul_pow]; omega)
  simp only [Nat.one_mul] at h
  generalize FairShare.S (2 ^ K) _ = A at h ⊢
  grind

/-! ## The machine -/

/-- A start that does not leave the map within `K` rounds runs on for at least `K` events. -/
theorem stays : ∀ K s, leaves K s = 0 → ∃ n s', K ≤ n ∧ orbit s n = some s'
  | 0, s, _ => ⟨0, s, Nat.le_refl _, rfl⟩
  | K + 1, s, h => by
    have more : ∀ j t, orbit s j = some t → ∀ n, orbit s (j + n) = orbit t n := by
      intro j t hj n
      induction n with
      | zero => exact hj
      | succ n ih => rw [← Nat.add_assoc, orbit, orbit, ih]
    cases e : rd s with
    | none => simp [leaves, e] at h
    | some s' =>
      simp only [leaves, e] at h
      obtain ⟨n, t, hn, ht⟩ := stays K s' h
      have : ∃ j, 1 ≤ j ∧ orbit s j = some s' := by
        unfold rd at e
        cases e₁ : next s with
        | none => simp [e₁] at e
        | some s₁ =>
          rw [e₁] at e
          simp only [Option.bind_some] at e
          split at e
          · exact ⟨2, by omega, by simp [orbit, e₁, e]⟩
          · cases e; exact ⟨1, by omega, by simp [orbit, e₁]⟩
      obtain ⟨j, hj, hs⟩ := this
      exact ⟨j + n, t, by omega, (more j s' hs n).trans ht⟩

theorem runs {K : Nat} {s : H98520.S} (g : Good s) (T : TM.Tape) (h : leaves K s = 0) :
    ∃ t c, K ≤ t ∧ TM.steps trans t (R (s.tape T)) = some c := by
  obtain ⟨n, s', hn, e⟩ := stays K s h
  obtain ⟨-, T', t, ht, hs⟩ := orbit_reach g T n s' e
  exact ⟨t, _, by omega, hs⟩

#print axioms rare

end H98520.Rare
