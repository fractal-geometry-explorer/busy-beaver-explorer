import Orbit
import TM.FairShare

/-!
# How rarely the number `k` catches up with `n`

The machine can leave the map only at a tail `Z k` with `n < 12 k + 12`.  Over `2^K` values of `n` in a row the remainders that
steer `K` binary digits of passes are exact coin flips.  A pass at a tail `X k` or `Y k` multiplies `n` by 9/8, and `k`
grows by a half at one remainder in eight and hardly changes at the others: on average it gains only a sixteenth.  So the weight
`(12 k + 100) / n` falls on average in every pass (`bound`), and it is at least 1 where the map ends.

`rare`: among any `8^j` values of `n` in a row from `N` on, with tail `1`, at most a share `100 / N` leaves the map within
`j` passes.
-/

namespace H70770.Rare

open TM
open TM.FairShare (S S_mul S_congr S_congr')

/-- 1 if the walk leaves the map on the first `K` binary digits of `n`, else 0.  A pass at `X`, `Y` uses three digits, the
others one. -/
def bad : Nat → Tail → Nat → Nat
  | K + 3, .X t, n => bad K (nextX t n).1 (nextX t n).2.1
  | K + 3, .Y t, n => bad K (nextY t n).1 (nextY t n).2.1
  | K + 1, .one, n => bad K (nextOne n).1 (nextOne n).2.1
  | K + 1, .Z t, n => if t = 0 ∨ n < 12 * t + 12 then 1 else bad K (nextZ t n).1 (nextZ t n).2.1
  | _, _, _ => 0

theorem bad_le (K : Nat) (T : Tail) (n : Nat) : bad K T n ≤ 1 := by
  fun_induction bad K T n <;> omega

/-- The weight of a tail. -/
def w : Tail → Nat
  | .one => 100
  | .X k | .Y k | .Z k => 12 * k + 100

theorem w_ge (T : Tail) : 100 ≤ w T := by cases T <;> simp only [w] <;> omega

/-- The next tail after `X t` and `Y t`, by the remainder of `n` mod 8, and what is added to `9 (n / 8)`. -/
def tX (t r : Nat) : Tail := (nextX t (r + 8)).1
def aX (t r : Nat) : Nat := (nextX t (r + 8)).2.1 - 9
def tY (t r : Nat) : Tail := (nextY t (r + 8)).1
def aY (t r : Nat) : Nat := (nextY t (r + 8)).2.1 - 9

theorem cases8 {r : Nat} (h : r < 8) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega

theorem casesT (t : Nat) : t = 0 ∨ t = 1 ∨ t = 2 ∨ (∃ s, t = 2 * s + 3) ∨ ∃ s, t = 2 * s + 4 := by
  rcases Nat.lt_or_ge t 3 with h | h
  · omega
  · obtain ⟨s, hs⟩ : ∃ s, t = 2 * s + 3 ∨ t = 2 * s + 4 := ⟨(t - 3) / 2, by omega⟩
    rcases hs with hs | hs
    · exact .inr (.inr (.inr (.inl ⟨s, hs⟩)))
    · exact .inr (.inr (.inr (.inr ⟨s, hs⟩)))

/-- A row of the table: the tail does not depend on `m`, and `n` grows by 9 with `m`. -/
def Row (f : Nat → Nat → Tail × Nat × Nat) (r : Nat) : Prop :=
  ∀ m t, (f m t).1 = (f 0 t).1 ∧ (f m t).2.1 = 9 * m + (f 0 t).2.1 ∧ 9 * r + 67 ≤ 8 * (f 0 t).2.1 ∧ (f 0 t).1 ≠ .Z 0

theorem rowX0 : Row fcX0 0 := by
  intro m t; unfold fcX0; split <;> (try split) <;> simp
theorem rowX1 : Row fcX1 1 := by
  intro m t; unfold fcX1; split <;> (try split) <;> simp
theorem rowX2 : Row fcX2 2 := by
  intro m t; simp [fcX2]
theorem rowX3 : Row fcX3 3 := by
  intro m t; unfold fcX3; split <;> (try split) <;> simp
theorem rowX4 : Row fcX4 4 := by
  intro m t; simp [fcX4]
theorem rowX5 : Row fcX5 5 := by
  intro m t; unfold fcX5; split <;> (try split) <;> simp
theorem rowX6 : Row fcX6 6 := by
  intro m t; unfold fcX6; split <;> (try split) <;> simp
theorem rowX7 : Row fcX7 7 := by
  intro m t; unfold fcX7; split <;> (try split) <;> simp
theorem rowY0 : Row fcY0 0 := by
  intro m t; unfold fcY0; split <;> (try split) <;> simp
theorem rowY1 : Row fcY1 1 := by
  intro m t; unfold fcY1; split <;> (try split) <;> simp
theorem rowY2 : Row fcY2 2 := by
  intro m t; unfold fcY2; split <;> (try split) <;> simp
theorem rowY3 : Row fcY3 3 := by
  intro m t; unfold fcY3; split <;> (try split) <;> simp
theorem rowY4 : Row fcY4 4 := by
  intro m t; unfold fcY4; split <;> (try split) <;> simp
theorem rowY5 : Row fcY5 5 := by
  intro m t; unfold fcY5; split <;> (try split) <;> simp
theorem rowY6 : Row fcY6 6 := by
  intro m t; unfold fcY6; split <;> (try split) <;> simp
theorem rowY7 : Row fcY7 7 := by
  intro m t; unfold fcY7; split <;> (try split) <;> simp

theorem X_step (t q r : Nat) (hr : r < 8) (hq : 1 ≤ q) : (nextX t (8 * q + r)).1 = tX t r ∧
    (nextX t (8 * q + r)).2.1 = 9 * q + aX t r ∧ 9 * r ≤ 8 * aX t r + 5 ∧ tX t r ≠ .Z 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have e : 8 * (m + 1) + r = 8 * m + r + 8 := by omega
  have e₁ : (8 * m + r) % 8 = r := by omega
  have e₂ : (8 * m + r) / 8 = m := by omega
  have e₃ : 8 * m % 8 = 0 := by omega
  have e₄ : 8 * m / 8 = m := by omega
  unfold tX aX
  rw [e]
  rcases cases8 hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [nextX, e₁, e₂, e₃, e₄]
  · have := rowX0 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowX1 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowX2 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowX3 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowX4 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowX5 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowX6 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowX7 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩

/-- The weights of the eight next tails: on average below `(9/8) (179/180)` of the old one. -/
theorem X_sum (t : Nat) : 20 * S 8 (fun r => w (tX t r)) ≤ 179 * (12 * t + 100) := by
  show 20 * (0 + w (fcX0 0 t).1 + w (fcX1 0 t).1 + w (fcX2 0 t).1 + w (fcX3 0 t).1 + w (fcX4 0 t).1 + w (fcX5 0 t).1 +
    w (fcX6 0 t).1 + w (fcX7 0 t).1) ≤ _
  rcases casesT t with rfl | rfl | rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩ <;>
    simp [fcX0, fcX1, fcX2, fcX3, fcX4, fcX5, fcX6, fcX7, w, Nat.add_mod] <;> omega

theorem Y_step (t q r : Nat) (hr : r < 8) (hq : 1 ≤ q) : (nextY t (8 * q + r)).1 = tY t r ∧
    (nextY t (8 * q + r)).2.1 = 9 * q + aY t r ∧ 9 * r ≤ 8 * aY t r + 5 ∧ tY t r ≠ .Z 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have e : 8 * (m + 1) + r = 8 * m + r + 8 := by omega
  have e₁ : (8 * m + r) % 8 = r := by omega
  have e₂ : (8 * m + r) / 8 = m := by omega
  have e₃ : 8 * m % 8 = 0 := by omega
  have e₄ : 8 * m / 8 = m := by omega
  unfold tY aY
  rw [e]
  rcases cases8 hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [nextY, e₁, e₂, e₃, e₄]
  · have := rowY0 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowY1 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowY2 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowY3 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowY4 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowY5 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowY6 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩
  · have := rowY7 m t; exact ⟨this.1, by dsimp; omega, by dsimp; omega, this.2.2.2⟩

/-- The weights of the eight next tails: on average below `(9/8) (179/180)` of the old one. -/
theorem Y_sum (t : Nat) : 20 * S 8 (fun r => w (tY t r)) ≤ 179 * (12 * t + 100) := by
  show 20 * (0 + w (fcY0 0 t).1 + w (fcY1 0 t).1 + w (fcY2 0 t).1 + w (fcY3 0 t).1 + w (fcY4 0 t).1 + w (fcY5 0 t).1 +
    w (fcY6 0 t).1 + w (fcY7 0 t).1) ≤ _
  rcases casesT t with rfl | rfl | rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩ <;>
    simp [fcY0, fcY1, fcY2, fcY3, fcY4, fcY5, fcY6, fcY7, w, Nat.add_mod] <;> omega

/-! ## Sums over blocks of starts -/

theorem S_le {g h : Nat → Nat} : ∀ {n}, (∀ t, t < n → g t ≤ h t) → S n g ≤ S n h
  | 0, _ => Nat.le_refl _
  | n + 1, e => Nat.add_le_add (S_le fun t ht => e t (by omega)) (e n (by omega))

theorem S_scale (g : Nat → Nat) (a : Nat) : ∀ n, S n g * a = S n (fun t => g t * a)
  | 0 => by simp [S]
  | n + 1 => by simp only [S]; rw [Nat.add_mul, S_scale g a n]

theorem S_one (n : Nat) : S n (fun _ => 1) = n := by rw [TM.FairShare.S_const, Nat.mul_one]

/-- An odd factor mixes the remainders mod 8. -/
theorem mix8 (α β : Nat) (h : α % 2 = 1) (g : Nat → Nat) : S 8 (fun c => g ((α * c + β) % 8)) = S 8 g := by
  have e : ∀ c, (α * c + β) % 8 = ((α % 8) * c + β % 8) % 8 := by
    intro c; rw [Nat.add_mod, Nat.mul_mod]; simp [Nat.add_mod, Nat.mul_mod]
  rw [S_congr (fun c => congrArg g (e c))]
  have ha : α % 8 = 1 ∨ α % 8 = 3 ∨ α % 8 = 5 ∨ α % 8 = 7 := by omega
  rcases ha with a | a | a | a <;> rcases cases8 (Nat.mod_lt β (by decide : 0 < 8)) with b | b | b | b | b | b | b | b <;>
    rw [a, b] <;> simp only [S, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] <;> omega

/-- A pass that uses three digits. -/
theorem pass8 {K α β t : Nat} {f : Nat → Nat → Tail × Nat × Nat} {T : Nat → Tail} {A : Nat → Nat} (hα : α % 2 = 1)
    (hβ : 100 ≤ β) (hw : 20 * S 8 (fun r => w (T r)) ≤ 179 * (12 * t + 100))
    (hf : ∀ q r, r < 8 → 1 ≤ q → (f t (8 * q + r)).1 = T r ∧ (f t (8 * q + r)).2.1 = 9 * q + A r ∧ 9 * r ≤ 8 * A r + 5 ∧
      T r ≠ .Z 0)
    (ih : ∀ T' α' β', α' % 2 = 1 → T' ≠ .Z 0 → S (2 ^ K) (fun t => bad K T' (α' * t + β')) * β' ≤ 2 ^ K * w T') :
    S (2 ^ (K + 3)) (fun u => bad K (f t (α * u + β)).1 (f t (α * u + β)).2.1) * β ≤ 2 ^ (K + 3) * (12 * t + 100) := by
  rw [Nat.pow_add, Nat.mul_comm (2 ^ K), S_mul]
  have h : ∀ c, S (2 ^ K) (fun u => bad K (f t (α * (8 * u + c) + β)).1 (f t (α * (8 * u + c) + β)).2.1) * (9 * β - 5) ≤
      w (T ((α * c + β) % 8)) * (8 * 2 ^ K) := by
    intro c
    have hr : (α * c + β) % 8 < 8 := Nat.mod_lt _ (by decide)
    have hq : β / 8 ≤ (α * c + β) / 8 := Nat.div_le_div_right (Nat.le_add_left _ _)
    have hs := fun u => hf (α * u + (α * c + β) / 8) _ hr (by omega)
    have e : ∀ u, bad K (f t (α * (8 * u + c) + β)).1 (f t (α * (8 * u + c) + β)).2.1 =
        bad K (T ((α * c + β) % 8)) (9 * α * u + (9 * ((α * c + β) / 8) + A ((α * c + β) % 8))) := by
      intro u
      have e₁ : α * (8 * u + c) + β = 8 * (α * u + (α * c + β) / 8) + (α * c + β) % 8 := by
        have : α * (8 * u + c) = 8 * (α * u) + α * c := by grind
        omega
      rw [e₁, (hs u).1, (hs u).2.1]
      congr 1; grind
    rw [S_congr e]
    have i := ih (T ((α * c + β) % 8)) (9 * α) (9 * ((α * c + β) / 8) + A ((α * c + β) % 8)) (by omega) (hs 0).2.2.2
    have hb : 9 * β - 5 ≤ 8 * (9 * ((α * c + β) / 8) + A ((α * c + β) % 8)) := by
      have := (hs 0).2.2.1; omega
    generalize S (2 ^ K) _ = B at i ⊢
    have := Nat.mul_le_mul_left B hb
    generalize 9 * ((α * c + β) / 8) + A ((α * c + β) % 8) = b at *
    generalize w _ = v at *
    generalize 2 ^ K = N at *
    grind
  have h₁ := S_le (n := 8) fun c _ => h c
  rw [← S_scale, ← S_scale, mix8 α β hα (fun r => w (T r))] at h₁
  show S 8 (fun c => S (2 ^ K) (fun u => bad K (f t (α * (8 * u + c) + β)).1 (f t (α * (8 * u + c) + β)).2.1)) * β ≤ _
  generalize S 8 (fun c => S (2 ^ K) _) = B at h₁ ⊢
  generalize S 8 (fun r => w (T r)) = V at h₁ hw
  have h₂ := Nat.mul_le_mul_left B (show 179 * β ≤ 20 * (9 * β - 5) by omega)
  have h₃ := Nat.mul_le_mul_left (8 * 2 ^ K) hw
  refine Nat.le_of_mul_le_mul_left (c := 179) ?_ (by decide)
  show 179 * (B * β) ≤ 179 * (8 * 2 ^ K * _)
  generalize 8 * 2 ^ K = N at *
  generalize 9 * β - 5 = b at *
  generalize 12 * t + 100 = v at *
  grind

/-- A pass that uses one digit and brings the tail back to `1` or `X 0`. -/
theorem pass2 {K α β v : Nat} {f : Nat → Tail × Nat × Nat} {T : Nat → Tail} (hα : α % 2 = 1) (hv : 100 ≤ v)
    (hT : ∀ r, T r = .one ∨ T r = .X 0)
    (hf : ∀ c, c < 2 → ∃ b, β ≤ b ∧ ∀ u, (f (α * (2 * u + c) + β)).1 = T ((α * c + β) % 2) ∧
      (f (α * (2 * u + c) + β)).2.1 = 3 * α * u + b)
    (ih : ∀ T' α' β', α' % 2 = 1 → T' ≠ .Z 0 → S (2 ^ K) (fun t => bad K T' (α' * t + β')) * β' ≤ 2 ^ K * w T') :
    S (2 ^ (K + 1)) (fun u => bad K (f (α * u + β)).1 (f (α * u + β)).2.1) * β ≤ 2 ^ (K + 1) * v := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ K), S_mul]
  have h : ∀ c, c < 2 → S (2 ^ K) (fun u => bad K (f (α * (2 * u + c) + β)).1 (f (α * (2 * u + c) + β)).2.1) * β ≤ 2 ^ K * v := by
    intro c hc
    obtain ⟨b, hb, hu⟩ := hf c hc
    have i := ih (T ((α * c + β) % 2)) (3 * α) b (by omega) (by rcases hT ((α * c + β) % 2) with h | h <;> rw [h] <;> simp)
    have hw : w (T ((α * c + β) % 2)) = 100 := by rcases hT ((α * c + β) % 2) with h | h <;> rw [h] <;> rfl
    rw [hw] at i
    rw [S_congr (fun u => by rw [(hu u).1, (hu u).2])]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hb) (Nat.le_trans i (Nat.mul_le_mul_left _ hv))
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  simp only [S, Nat.zero_add]
  rw [Nat.add_mul]
  generalize 2 ^ K = N at *
  grind

theorem one_step (q r : Nat) (hr : r < 2) (hq : 1 ≤ q) : (nextOne (2 * q + r)).1 = (if r = 0 then .one else .X 0) ∧
    (nextOne (2 * q + r)).2.1 = 3 * q + (if r = 0 then 3 else 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · rw [show 2 * (m + 1) + 0 = 2 * m + 2 by omega]
    simp only [nextOne]
    rw [ite_eq_left (by omega)]; exact ⟨rfl, by simp only [ite_true]; omega⟩
  · rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega]
    simp only [nextOne]
    rw [ite_eq_right (by omega)]; exact ⟨rfl, by simp only [Nat.one_ne_zero, ite_false]; omega⟩

theorem Z_step (t q r : Nat) (hr : r < 2) (ht : 1 ≤ t) (hq : 6 * t + 6 ≤ q) :
    (nextZ t (2 * q + r)).1 = (if r = 0 then .one else .X 0) ∧
    (nextZ t (2 * q + r)).2.1 + (9 * ((t - 1) / 2) + (if t % 2 = 1 then r else 6 + r)) = 3 * q := by
  unfold nextZ
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rcases (by omega : t % 2 = 1 ∨ t % 2 = 0) with h | h <;>
    simp [h] <;> omega

/-- **The count.** -/
theorem bound (K : Nat) : ∀ T α β, α % 2 = 1 → T ≠ .Z 0 → S (2 ^ K) (fun t => bad K T (α * t + β)) * β ≤ 2 ^ K * w T := by
  induction K using Nat.strongRecOn with
  | _ K ih =>
  intro T α β hα hT
  have hle : S (2 ^ K) (fun t => bad K T (α * t + β)) ≤ 2 ^ K := by
    have := S_le (n := 2 ^ K) fun t _ => bad_le K T (α * t + β)
    rwa [S_one] at this
  by_cases hβ : β ≤ w T
  · exact Nat.mul_le_mul hle hβ
  have zero : (∀ n, bad K T n = 0) → S (2 ^ K) (fun t => bad K T (α * t + β)) * β ≤ 2 ^ K * w T := by
    intro h; rw [S_congr (fun t => h _), TM.FairShare.S_const]; simp
  have hw := w_ge T
  match K, T with
  | 0, _ | 1, .X _ | 2, .X _ | 1, .Y _ | 2, .Y _ => exact zero fun n => by simp [bad]
  | K + 3, .X t =>
    exact pass8 hα (by omega) (X_sum t) (fun q r hr hq => X_step t q r hr hq) (ih K (by omega))
  | K + 3, .Y t =>
    exact pass8 hα (by omega) (Y_sum t) (fun q r hr hq => Y_step t q r hr hq) (ih K (by omega))
  | K + 1, .one =>
    rw [S_congr fun u => show bad (K + 1) .one (α * u + β) = bad K (nextOne (α * u + β)).1 (nextOne (α * u + β)).2.1 by rw [bad]]
    refine pass2 (α := α) (β := β) (f := nextOne) (T := fun r => if r = 0 then .one else .X 0) hα (Nat.le_refl _)
      (fun r => by split <;> simp) (fun c hc => ?_) (ih K (by omega))
    have hq : β / 2 ≤ (α * c + β) / 2 := Nat.div_le_div_right (Nat.le_add_left _ _)
    have hr : (α * c + β) % 2 < 2 := Nat.mod_lt _ (by decide)
    refine ⟨3 * ((α * c + β) / 2) + if (α * c + β) % 2 = 0 then 3 else 2, by split <;> omega, fun u => ?_⟩
    have e₁ : α * (2 * u + c) + β = 2 * (α * u + (α * c + β) / 2) + (α * c + β) % 2 := by
      have : α * (2 * u + c) = 2 * (α * u) + α * c := by grind
      omega
    have h := one_step (α * u + (α * c + β) / 2) _ hr (by omega)
    rw [e₁, h.1, h.2]; exact ⟨rfl, by grind⟩
  | K + 1, .Z t =>
    have ht : 1 ≤ t := Nat.pos_of_ne_zero fun h => hT (by rw [h])
    simp only [w] at hβ hw ⊢
    have e : ∀ u, bad (K + 1) (.Z t) (α * u + β) = bad K (nextZ t (α * u + β)).1 (nextZ t (α * u + β)).2.1 := by
      intro u; rw [bad, ite_eq_right (by omega)]
    rw [S_congr e]
    refine pass2 (f := nextZ t) (T := fun r => if r = 0 then .one else .X 0) hα hw
      (fun r => by split <;> simp) (fun c hc => ?_) (ih K (by omega))
    have hq : β / 2 ≤ (α * c + β) / 2 := Nat.div_le_div_right (Nat.le_add_left _ _)
    have hr : (α * c + β) % 2 < 2 := Nat.mod_lt _ (by decide)
    refine ⟨3 * ((α * c + β) / 2) - (9 * ((t - 1) / 2) + (if t % 2 = 1 then (α * c + β) % 2 else 6 + (α * c + β) % 2)),
      by split <;> omega, fun u => ?_⟩
    have e₁ : α * (2 * u + c) + β = 2 * (α * u + (α * c + β) / 2) + (α * c + β) % 2 := by
      have : α * (2 * u + c) = 2 * (α * u) + α * c := by grind
      omega
    have h := Z_step t (α * u + (α * c + β) / 2) _ hr ht (by omega)
    rw [e₁, h.1]
    refine ⟨rfl, ?_⟩
    have h2 := h.2
    have : 3 * α * u = 3 * (α * u) := by grind
    split at h2 <;> simp_all <;> omega

/-! ## Passes -/

/-- 1 if the walk leaves the map within `j` passes, else 0. -/
def leaves : Nat → Tail → Nat → Nat
  | 0, _, _ => 0
  | j + 1, T, n => match next T n with
    | none => 1
    | some (T', n', _) => leaves j T' n'

theorem leaves_le_bad : ∀ j K T n, 3 * j ≤ K → leaves j T n ≤ bad K T n
  | 0, _, _, _, _ => Nat.zero_le _
  | j + 1, K, T, n, h => by
    obtain ⟨K, rfl⟩ : ∃ i, K = i + 3 := ⟨K - 3, by omega⟩
    cases T with
    | one => exact leaves_le_bad j (K + 2) _ _ (by omega)
    | X t => exact leaves_le_bad j K _ _ (by omega)
    | Y t => exact leaves_le_bad j K _ _ (by omega)
    | Z t =>
      rw [leaves, next, bad]
      by_cases hc : t = 0 ∨ n < 12 * t + 12
      · rw [ite_eq_left hc, ite_eq_left hc]; exact Nat.le_refl _
      · rw [ite_eq_right hc, ite_eq_right hc]; exact leaves_le_bad j (K + 2) _ _ (by omega)

/-- From any tail but `Z 0`: among any `8^j` values of `n` in a row from `N` on, at most a share `(12 k + 100) / N` leaves the map
within `j` passes. -/
theorem rare_tail (j N : Nat) (T : Tail) (hT : T ≠ .Z 0) : N * S (8 ^ j) (fun t => leaves j T (t + N)) ≤ w T * 8 ^ j := by
  have h := bound (3 * j) T 1 N rfl hT
  have h₁ : S (2 ^ (3 * j)) (fun t => leaves j T (t + N)) ≤ S (2 ^ (3 * j)) (fun t => bad (3 * j) T (1 * t + N)) :=
    S_le fun t _ => by rw [Nat.one_mul]; exact leaves_le_bad j _ _ _ (Nat.le_refl _)
  rw [show 8 ^ j = 2 ^ (3 * j) by rw [Nat.pow_mul]]
  have h₂ := Nat.mul_le_mul_right N h₁
  rw [Nat.mul_comm N, Nat.mul_comm (w T)]
  exact Nat.le_trans h₂ h

/-- **Rare.**  Among any `8^j` values of `n` in a row from `N` on, with tail `1`, at most a share `100 / N` leaves the map within
`j` passes. -/
theorem rare (j N : Nat) : N * S (8 ^ j) (fun t => leaves j .one (t + N)) ≤ 100 * 8 ^ j :=
  rare_tail j N .one (by simp)

/-- A start that does not leave the map within `j` passes runs for at least `j` steps without a halt. -/
theorem runs {j : Nat} {T : Tail} {n : Nat} (h : leaves j T n = 0) : ∃ t c, j ≤ t ∧ steps t (Ev n T) = some c := by
  have ho : ∀ j T n, leaves j T n = 0 → ∃ p, orbit j T n = some p := by
    intro j
    induction j with
    | zero => intro T n _; exact ⟨_, rfl⟩
    | succ j ih =>
      intro T n h
      simp only [leaves] at h
      simp only [orbit]
      split at h
      · cases h
      · next T' n' s e =>
        obtain ⟨p, hp⟩ := ih _ _ h
        rw [e]; exact ⟨_, by simp only [hp]; rfl⟩
  obtain ⟨⟨T', n', t⟩, e⟩ := ho j T n h
  exact ⟨t, _, orbit_steps_ge _ _ _ _ _ _ e, orbit_sound _ _ _ _ _ _ e⟩

#print axioms rare
#print axioms runs

end H70770.Rare
