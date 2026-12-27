/-!
# How a countdown ends: the abstract walk

`adv` is one round of the walk of `Plane.lean` with its counter `f`, down to the end of the countdown: `halt`, or `new`
(the counter is empty in form k4, and the next events build a large new counter).  This file counts endings over many
starting numbers; `EndingRun.lean` ties `adv` to the machine.

A form with counter `f` gets the value `V` (in units of 1/9): 1 for k3, a, b; `1 + 4/2^f` for k7; `1 + 2/2^f` for k6;
`1 - 2/2^f` for k4; 9 for `halt`; 0 for `new`.  Averaged over the remainder of `n` mod 4 the value does not change in a
round, and the remainders stay evenly spread (`sum_le`: `n = α t + β` with `α` odd stays of that kind, or becomes
`α = 2 mod 4` in form k4, where the value is also kept).  So the share of halting starts tends to `V / 9`.
-/

namespace H279.Ending

inductive F where
  | k3 | k4 | k6 | k7 | a | b
  deriving DecidableEq

/-- A form with its counter, or an ending. -/
inductive D where
  | run (s : F) (f : Nat)
  | halt
  | new

/-- The rules: `n = 4 m + r` becomes `a m + b p + c` and `p` becomes `a' m + b' p + c'` (as `T` in `Plane.lean`; the
first line is k7 with an empty counter). -/
def co (s : F) (f r : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  if s = .k7 ∧ f = 0 then (if r = 0 then (3, 2, 26, 0, 0, 0) else (3, 2, 30, 0, 0, 0)) else
  match s, r with
  | .k3, 0 => (3, 0, 1, 3, 1, 0)
  | .k3, 1 => (3, 0, 0, 3, 1, 1)
  | .k3, 2 => (3, 2, 4, 3, 1, 3)
  | .k3, _ => (3, 2, 3, 3, 1, 4)
  | .k4, 0 => (6, 2, 21, 3, 1, 10)
  | .k4, 1 => (3, 0, 3, 0, 1, 2)
  | .k4, 2 => (3, 0, 2, 0, 1, 2)
  | .k4, _ => (6, 2, 27, 3, 1, 12)
  | .k6, 0 => (3, 0, 1, 3, 1, 7)
  | .k6, 1 => (3, 2, 1, 3, 1, 0)
  | .k6, 2 => (3, 2, 0, 3, 1, 1)
  | .k6, _ => (3, 0, 5, 3, 1, 9)
  | .k7, 0 => (3, 2, 16, 3, 1, 12)
  | .k7, 1 => (3, 0, 11, 3, 1, 20)
  | .k7, 2 => (3, 0, 10, 3, 1, 21)
  | .k7, _ => (3, 2, 20, 3, 1, 14)
  | .a, 0 => (7, 2, 9, 7, 1, 11)
  | .a, 1 => (7, 0, 13, 7, 1, 11)
  | .a, 2 => (7, 0, 13, 7, 1, 13)
  | .a, _ => (7, 2, 16, 7, 1, 16)
  | .b, 0 => (7, 2, 7, 7, 1, 9)
  | .b, 1 => (7, 0, 11, 7, 1, 9)
  | .b, 2 => (7, 0, 11, 7, 1, 11)
  | .b, _ => (7, 2, 14, 7, 1, 14)

/-- The next form and counter, by the remainder `r` of `n` mod 4. -/
def out (s : F) (f r : Nat) : D :=
  match s, f, r with
  | .k7, 0, 0 => .run .k3 2
  | .k7, 0, 1 => .halt
  | .k7, 0, 2 => .halt
  | .k7, 0, _ => .run .k3 2
  | .k4, 0, _ => .new
  | .k4, 1, _ => .new
  | .k3, f, 0 => .run .k6 f
  | .k3, f, 1 => .run .k6 f
  | .k3, f, _ => .run .k4 f
  | .k4, f, 0 => .run .k4 (f - 1)
  | .k4, f, 1 => .run .b f
  | .k4, f, 2 => .run .a f
  | .k4, f, _ => .run .k4 (f - 1)
  | .k6, f, 0 => .run .k3 f
  | .k6, f, 1 => .run .k7 f
  | .k6, f, 2 => .run .k7 f
  | .k6, f, _ => .run .k3 f
  | .k7, f, 0 => .run .k7 (f - 1)
  | .k7, f, 1 => .run .k3 (f - 1)
  | .k7, f, 2 => .run .k3 (f - 1)
  | .k7, f, _ => .run .k7 (f - 1)
  | _, f, 0 => .run .k4 (f - 1)
  | _, f, 1 => .run .k6 (f - 1)
  | _, f, 2 => .run .k6 (f - 1)
  | _, f, _ => .run .k4 (f - 1)

/-- A state of the walk: the form, and the two numbers (unused at an ending). -/
abbrev X := D × Nat × Nat

/-- One round.  A k3 with an empty counter goes to a k3 with counter 2 without a look at `n`. -/
def adv : X → X
  | (.run s f, n, p) =>
    if s = .k3 ∧ f = 0 then (.run .k3 2, n - 2, 0) else
    let c := co s f (n % 4)
    (out s f (n % 4), c.1 * (n / 4) + c.2.1 * p + c.2.2.1, c.2.2.2.1 * (n / 4) + c.2.2.2.2.1 * p + c.2.2.2.2.2)
  | x => x

def advs : Nat → X → X
  | 0, x => x
  | j + 1, x => advs j (adv x)

/-! ## Sums -/

def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => S n g + g n

theorem S_congr {g h : Nat → Int} (e : ∀ t, g t = h t) (n : Nat) : S n g = S n h := by rw [funext e]

theorem S_two (g : Nat → Int) : ∀ M, S (2 * M) g = S M (fun u => g (2 * u)) + S M (fun u => g (2 * u + 1))
  | 0 => rfl
  | M + 1 => by
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega]
    simp only [S, S_two g M]
    omega

theorem S_const (c : Int) : ∀ M : Nat, S M (fun _ => c) = M * c
  | 0 => by simp [S]
  | M + 1 => by simp only [S, S_const c M]; rw [Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem S_four (g : Nat → Int) (M : Nat) : S (4 * M) g = S M (fun u => g (4 * u)) + S M (fun u => g (4 * u + 1)) +
    S M (fun u => g (4 * u + 2)) + S M (fun u => g (4 * u + 3)) := by
  rw [show 4 * M = 2 * (2 * M) by omega, S_two, S_two, S_two]
  have e₁ : ∀ u, g (2 * (2 * u)) = g (4 * u) := fun u => congrArg g (by omega)
  have e₂ : ∀ u, g (2 * (2 * u + 1)) = g (4 * u + 2) := fun u => congrArg g (by omega)
  have e₃ : ∀ u, g (2 * (2 * u) + 1) = g (4 * u + 1) := fun u => congrArg g (by omega)
  have e₄ : ∀ u, g (2 * (2 * u + 1) + 1) = g (4 * u + 3) := fun u => congrArg g (by omega)
  simp only [e₁, e₂, e₃, e₄]
  omega

/-! ## Values that do not grow on average -/

/-- The counters that occur: k4 and k6 have at least 1, a and b at least 2. -/
def Side (B : Nat) (s : F) (f : Nat) : Prop := f ≤ B ∧ (s = .k4 ∨ s = .k6 → 1 ≤ f) ∧ (s = .a ∨ s = .b → 2 ≤ f)

/-- `A j` values the outcomes with `j` rounds to go, and does not grow on average in the last `k` rounds. -/
structure Super (B k : Nat) (A : Nat → D → Int) : Prop where
  four : ∀ j s f, j < k → Side B s f → ¬(s = .k3 ∧ f = 0) →
    A j (out s f 0) + A j (out s f 1) + A j (out s f 2) + A j (out s f 3) ≤ 4 * A (j + 1) (.run s f)
  two : ∀ j f, j < k → 1 ≤ f → f ≤ B → A j (out .k4 f 1) + A j (out .k4 f 3) ≤ 2 * A (j + 1) (.run .k4 f)
  zero : ∀ j, j < k → A j (.run .k3 2) ≤ A (j + 1) (.run .k3 0)
  halt : ∀ j, A j .halt ≤ A (j + 1) .halt
  new : ∀ j, A j .new ≤ A (j + 1) .new

variable {B k : Nat} {A : Nat → D → Int}

theorem advs_end {d : D} (hd : ∀ s f, d ≠ .run s f) : ∀ j n p, (advs j (d, n, p)).1 = d
  | 0, _, _ => rfl
  | j + 1, n, p => by
    have : adv (d, n, p) = (d, n, p) := by
      cases d with
      | run s f => exact absurd rfl (hd s f)
      | halt => rfl
      | new => rfl
    rw [advs, this]; exact advs_end hd j n p

theorem Super.le_end (hA : Super B k A) : ∀ j, A 0 .halt ≤ A j .halt ∧ A 0 .new ≤ A j .new
  | 0 => ⟨Int.le_refl _, Int.le_refl _⟩
  | j + 1 => ⟨Int.le_trans (hA.le_end j).1 (hA.halt j), Int.le_trans (hA.le_end j).2 (hA.new j)⟩

/-- The spread of the first number `α t + β`: all remainders mod 4, or the odd ones in form k4. -/
def Spread (s : F) (α β : Nat) : Prop := α % 2 = 1 ∨ (s = .k4 ∧ α % 4 = 2 ∧ β % 2 = 1)

set_option maxHeartbeats 2000000 in
/-- Where a rule leads, the first number is spread again, and the counters are as they should be. -/
theorem rule_ok {s : F} {f r : Nat} (hB : 2 ≤ B) (hs : Side B s f) (h0 : ¬(s = .k3 ∧ f = 0)) (hr : r < 4) {s' : F} {f' : Nat}
    (ho : out s f r = .run s' f') : Side B s' f' ∧ 3 ≤ (co s f r).1 ∧
      ∀ μ π q ρ, μ % 2 = 1 → π % 2 = 0 →
        Spread s' ((co s f r).1 * μ + (co s f r).2.1 * π) ((co s f r).1 * q + (co s f r).2.1 * ρ + (co s f r).2.2.1) := by
  obtain ⟨h₁, h₂, h₃⟩ := hs
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> cases s <;>
    rcases f with _ | _ | g <;>
    first
      | exact absurd ⟨rfl, rfl⟩ h0
      | (have := h₂ (.inl rfl); omega)
      | (have := h₂ (.inr rfl); omega)
      | (have := h₃ (.inl rfl); omega)
      | (have := h₃ (.inr rfl); omega)
      | (cases ho; done)
      | (cases ho
         refine ⟨⟨by omega, by simp, by simp⟩, by simp [co], ?_⟩
         intro μ π q ρ hμ hπ
         simp [co, Spread]
         try omega)

/-- **The mean value does not grow**, over `2^K` starting numbers `α t + β`. -/
theorem sum_le (hB : 2 ≤ B) (hA : Super B k A) : ∀ (j K : Nat) (s : F) (f α β γ δ : Nat), j ≤ k → Side B s f → Spread s α β → 2 * j ≤ K →
    4 ^ j ≤ β → S (2 ^ K) (fun t => A 0 (advs j (.run s f, α * t + β, γ * t + δ)).1) ≤ 2 ^ K * A j (.run s f)
  | 0, K, s, f, α, β, γ, δ, _, _, _, _, _ => by
    simp only [advs, S_const]; push_cast; exact Int.le_refl _
  | j + 1, K, s, f, α, β, γ, δ, hk, hs, hα, hK, hβ => by
    have hβ' : 4 * 4 ^ j ≤ β := by rw [Nat.pow_succ] at hβ; omega
    have h4j : 1 ≤ 4 ^ j := Nat.pow_pos (by decide)
    by_cases h0 : s = .k3 ∧ f = 0
    · obtain ⟨rfl, rfl⟩ := h0
      have ih := sum_le hB hA j K .k3 2 α (β - 2) 0 0 (by omega) ⟨hB, by simp, by simp⟩
        (hα.elim .inl fun h => absurd h.1 (by simp)) (by omega) (by omega)
      have e : ∀ t, A 0 (advs (j + 1) (.run .k3 0, α * t + β, γ * t + δ)).1 =
          A 0 (advs j (.run .k3 2, α * t + (β - 2), 0 * t + 0)).1 := by
        intro t
        rw [advs, adv, ite_eq_left ⟨rfl, rfl⟩, show α * t + β - 2 = α * t + (β - 2) by omega]
        simp
      rw [S_congr e]
      exact Int.le_trans ih (Int.mul_le_mul_of_nonneg_left (hA.zero j hk) (Int.pow_nonneg (by decide)))
    · -- one remainder
      have key : ∀ (L r μ π q ρ : Nat), 2 * j ≤ L → r < 4 → μ % 2 = 1 → π % 2 = 0 → 4 ^ j ≤ q →
          S (2 ^ L) (fun u => A 0 (advs (j + 1) (.run s f, 4 * (μ * u + q) + r, π * u + ρ)).1) ≤
            2 ^ L * A j (out s f r) := by
        intro L r μ π q ρ hL hr hμ hπ hq
        have e : ∀ u, advs (j + 1) (.run s f, 4 * (μ * u + q) + r, π * u + ρ) =
            advs j (out s f r, (co s f r).1 * (μ * u + q) + (co s f r).2.1 * (π * u + ρ) + (co s f r).2.2.1,
              (co s f r).2.2.2.1 * (μ * u + q) + (co s f r).2.2.2.2.1 * (π * u + ρ) + (co s f r).2.2.2.2.2) := by
          intro u
          rw [advs, adv, ite_eq_right h0, show (4 * (μ * u + q) + r) % 4 = r by omega,
            show (4 * (μ * u + q) + r) / 4 = μ * u + q by omega]
        rw [S_congr (fun u => by rw [e])]
        cases ho : out s f r with
        | halt =>
          simp only [advs_end (d := .halt) (by simp), S_const]; push_cast
          exact Int.mul_le_mul_of_nonneg_left (hA.le_end j).1 (Int.pow_nonneg (by decide))
        | new =>
          simp only [advs_end (d := .new) (by simp), S_const]; push_cast
          exact Int.mul_le_mul_of_nonneg_left (hA.le_end j).2 (Int.pow_nonneg (by decide))
        | run s' f' =>
          obtain ⟨h₁, h₂, h₃⟩ := rule_ok hB hs h0 hr ho
          have ih := sum_le hB hA j L s' f' _ _ ((co s f r).2.2.2.1 * μ + (co s f r).2.2.2.2.1 * π)
            ((co s f r).2.2.2.1 * q + (co s f r).2.2.2.2.1 * ρ + (co s f r).2.2.2.2.2) (by omega) h₁ (h₃ μ π q ρ hμ hπ) hL
            (by have := Nat.mul_le_mul h₂ hq; omega)
          refine Int.le_trans (Int.le_of_eq (S_congr (fun u => ?_) _)) ih
          congr 4 <;> grind
      rcases hα with hα | ⟨rfl, hα, hb⟩
      · obtain ⟨L, rfl⟩ : ∃ L, K = L + 2 := ⟨K - 2, by omega⟩
        have hL : 2 * j ≤ L := by omega
        rw [show 2 ^ (L + 2) = 4 * 2 ^ L by rw [Nat.pow_add]; omega, S_four]
        have one : ∀ c, S (2 ^ L) (fun u => A 0 (advs (j + 1) (.run s f, α * (4 * u + c) + β, γ * (4 * u + c) + δ)).1) ≤
            2 ^ L * A j (out s f ((α * c + β) % 4)) := by
          intro c
          have := key L ((α * c + β) % 4) α (4 * γ) ((α * c + β) / 4) (γ * c + δ) hL (Nat.mod_lt _ (by decide)) hα (by omega)
            (by omega)
          refine Int.le_trans (Int.le_of_eq (S_congr (fun u => ?_) _)) this
          have := Nat.div_add_mod (α * c + β) 4
          congr 4 <;> grind
        have h₀ := one 0; have h₁ := one 1; have h₂ := one 2; have h₃ := one 3
        have h := hA.four j s f hk hs h0
        have hp : A j (out s f ((α * 0 + β) % 4)) + A j (out s f ((α * 1 + β) % 4)) + A j (out s f ((α * 2 + β) % 4)) +
            A j (out s f ((α * 3 + β) % 4)) = A j (out s f 0) + A j (out s f 1) + A j (out s f 2) + A j (out s f 3) := by
          rcases (by omega : α % 4 = 1 ∨ α % 4 = 3) with a | a <;>
            rcases (by omega : β % 4 = 0 ∨ β % 4 = 1 ∨ β % 4 = 2 ∨ β % 4 = 3) with b | b | b | b <;>
            simp [Nat.add_mod, Nat.mul_mod, a, b] <;> omega
        have h' := Int.mul_le_mul_of_nonneg_left (hp ▸ h) (Int.pow_nonneg (by decide) : (0 : Int) ≤ 2 ^ L)
        simp only [Nat.add_zero] at h₀
        rw [show (2 : Int) ^ (L + 2) = 4 * 2 ^ L by rw [Int.pow_add]; omega]
        grind
      · obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
        obtain ⟨a, rfl⟩ : ∃ a, α = 4 * a + 2 := ⟨α / 4, by omega⟩
        have hL : 2 * j ≤ L := by omega
        rw [show 2 ^ (L + 1) = 2 * 2 ^ L by rw [Nat.pow_succ]; omega, S_two]
        have one : ∀ c, S (2 ^ L) (fun u => A 0 (advs (j + 1) (.run .k4 f, (4 * a + 2) * (2 * u + c) + β, γ * (2 * u + c) + δ)).1) ≤
            2 ^ L * A j (out .k4 f (((4 * a + 2) * c + β) % 4)) := by
          intro c
          have := key L (((4 * a + 2) * c + β) % 4) (2 * a + 1) (2 * γ) (((4 * a + 2) * c + β) / 4) (γ * c + δ) hL
            (Nat.mod_lt _ (by decide)) (by omega) (by omega) (by omega)
          refine Int.le_trans (Int.le_of_eq (S_congr (fun u => ?_) _)) this
          have := Nat.div_add_mod ((4 * a + 2) * c + β) 4
          congr 4 <;> grind
        have h₀ := one 0; have h₁ := one 1
        have h := hA.two j f hk (hs.2.1 (.inl rfl)) hs.1
        have hp : A j (out .k4 f (((4 * a + 2) * 0 + β) % 4)) + A j (out .k4 f (((4 * a + 2) * 1 + β) % 4)) =
            A j (out .k4 f 1) + A j (out .k4 f 3) := by
          rcases (by omega : β % 4 = 1 ∨ β % 4 = 3) with b | b
          · rw [show ((4 * a + 2) * 0 + β) % 4 = 1 by omega, show ((4 * a + 2) * 1 + β) % 4 = 3 by omega]
          · rw [show ((4 * a + 2) * 0 + β) % 4 = 3 by omega, show ((4 * a + 2) * 1 + β) % 4 = 1 by omega]; omega
        have h' := Int.mul_le_mul_of_nonneg_left (hp ▸ h) (Int.pow_nonneg (by decide) : (0 : Int) ≤ 2 ^ L)
        simp only [Nat.add_zero] at h₀
        rw [show (2 : Int) ^ (L + 1) = 2 * 2 ^ L by rw [Int.pow_succ]; omega]
        grind

/-! ## The three values -/

/-- The value of a form, times `2^B`. -/
def val (B : Nat) : D → Int
  | .run .k7 f => 2 ^ B + 4 * 2 ^ (B - f)
  | .run .k6 f => 2 ^ B + 2 * 2 ^ (B - f)
  | .run .k4 f => 2 ^ B - 2 * 2 ^ (B - f)
  | .run _ _ => 2 ^ B
  | .halt => 9 * 2 ^ B
  | .new => 0

theorem half {B f : Nat} (h : f + 1 ≤ B) : (2 : Int) ^ (B - f) = 2 * 2 ^ (B - (f + 1)) := by
  rw [show B - f = B - (f + 1) + 1 by omega, Int.pow_succ]; omega

/-- **The value is kept exactly**, so it and its negative do not grow. -/
theorem val_super (e : Int) (he : e = 1 ∨ e = -1) : Super B k (fun _ d => e * val B d) := by
  have fin : ∀ a b : Int, a = b → e * a ≤ e * b := fun a b h => by rw [h]; exact Int.le_refl _
  refine ⟨?_, ?_, fun _ _ => Int.le_refl _, fun _ => Int.le_refl _, fun _ => Int.le_refl _⟩
  · intro j s f _ ⟨h₁, h₂, h₃⟩ h0
    have : ∀ a b c d g : Int, a + b + c + d = 4 * g → e * a + e * b + e * c + e * d ≤ 4 * (e * g) := by
      intro a b c d g h; rcases he with rfl | rfl <;> omega
    apply this
    rcases f with _ | _ | g
    · cases s <;> simp [out, val] at * <;> omega
    · have := half (B := B) (f := 0) (by omega)
      cases s <;> simp [out, val] at * <;> omega
    · have := half (B := B) (f := g + 1) (by omega)
      cases s <;> simp [out, val] at * <;> omega
  · intro j f _ h₀ h₁
    have : ∀ a b g : Int, a + b = 2 * g → e * a + e * b ≤ 2 * (e * g) := by
      intro a b g h; rcases he with rfl | rfl <;> omega
    apply this
    rcases f with _ | _ | g
    · omega
    · have := half (B := B) (f := 0) (by omega)
      simp [out, val] at *; omega
    · have := half (B := B) (f := g + 1) (by omega)
      simp [out, val] at *; omega

/-- The expected number of rounds that are left is at most this. -/
def len : D → Int
  | .run .k3 0 => 14
  | .run .k3 (f + 1) => 4 * (f + 1) + 5
  | .run .k4 f => 4 * f
  | .run .k6 f => 4 * f + 8
  | .run .k7 f => 4 * f + 8
  | .run _ f => 4 * f + 1
  | _ => 0

/-- `len` with the rounds made so far, `j` of `k` being left; 0 once the countdown has ended. -/
def clock (k j : Nat) : D → Int
  | .run s f => len (.run s f) + (k - j)
  | _ => 0

/-- **A countdown is short on average**: `len` falls by at least 1 a round. -/
theorem clock_super : Super B k (clock k) := by
  refine ⟨?_, ?_, ?_, fun _ => Int.le_refl _, fun _ => Int.le_refl _⟩
  · intro j s f hj ⟨h₁, h₂, h₃⟩ h0
    rcases f with _ | _ | _ | g <;> cases s <;> simp [out, clock, len] at * <;> omega
  · intro j f hj h₀ h₁
    rcases f with _ | _ | _ | g <;> simp [out, clock, len] at * <;> omega
  · intro j hj
    simp [clock, len]; omega

theorem adv_side (hB : 2 ≤ B) {s : F} {f n p : Nat} (hs : Side B s f) :
    ∀ s' f', (adv (.run s f, n, p)).1 = .run s' f' → Side B s' f' := by
  intro s' f' h
  by_cases h0 : s = .k3 ∧ f = 0
  · rw [adv, ite_eq_left h0] at h; cases h; exact ⟨hB, by simp, by simp⟩
  · rw [adv, ite_eq_right h0] at h
    exact (rule_ok hB hs h0 (Nat.mod_lt _ (by decide)) h).1

theorem advs_side (hB : 2 ≤ B) : ∀ (j : Nat) (x : X), (∀ s f, x.1 = .run s f → Side B s f) →
    ∀ s f, (advs j x).1 = .run s f → Side B s f
  | 0, _, h => h
  | j + 1, (d, n, p), h => by
    refine advs_side hB j _ ?_
    cases d with
    | run s f => exact adv_side hB (h s f rfl)
    | halt => intro s f h; cases h
    | new => intro s f h; cases h

/-! ## The share of halting starts -/

/-- How a countdown stands after `k` rounds from form k3 with counter `f`, first number `4^k + t` and second number
`p`. -/
def fate (k f p t : Nat) : D := (advs k (.run .k3 f, t + 4 ^ k, p)).1

def isHalt : D → Int
  | .halt => 1
  | _ => 0
def isNew : D → Int
  | .new => 1
  | _ => 0
def isRun : D → Int
  | .run _ _ => 1
  | _ => 0

theorem S_mono {g h : Nat → Int} (e : ∀ t, g t ≤ h t) : ∀ n, S n g ≤ S n h
  | 0 => Int.le_refl _
  | n + 1 => Int.add_le_add (S_mono e n) (e n)

theorem S_mul (c : Int) (g : Nat → Int) : ∀ n, S n (fun t => c * g t) = c * S n g
  | 0 => by simp [S]
  | n + 1 => by simp only [S, S_mul c g n, Int.mul_add]

theorem S_add (g h : Nat → Int) : ∀ n, S n (fun t => g t + h t) = S n g + S n h
  | 0 => rfl
  | n + 1 => by simp only [S, S_add g h n]; omega

theorem pow_two_four (k : Nat) : 2 ^ (2 * k) = 4 ^ k := by rw [Nat.pow_mul]

theorem fate_le {A : Nat → D → Int} {B f : Nat} (hB : 2 ≤ B) (hf : f ≤ B) (hA : Super B k A) (p : Nat) :
    S (4 ^ k) (fun t => A 0 (fate k f p t)) ≤ 4 ^ k * A k (.run .k3 f) := by
  have h := sum_le hB hA k (2 * k) .k3 f 1 (4 ^ k) 0 p (Nat.le_refl _) ⟨hf, by simp, by simp⟩ (.inl rfl) (Nat.le_refl _)
    (Nat.le_refl _)
  rw [pow_two_four, show (2 : Int) ^ (2 * k) = 4 ^ k by rw [Int.pow_mul]; rfl] at h
  simpa [fate] using h

theorem fate_side {B f : Nat} (hB : 2 ≤ B) (hf : f ≤ B) (k p t : Nat) :
    ∀ s g, fate k f p t = .run s g → Side B s g := by
  refine advs_side hB k _ ?_
  intro s g h; cases h; exact ⟨hf, by simp, by simp⟩

/-- **The share of halting starts tends to 1/9.**  Of the `4^k` starts, at most one in nine has halted within `k`
rounds; at least one in nine less 5/9 of the undecided ones; and the undecided ones are at most `(4 f + 14) / k` of all. -/
theorem share (k f p : Nat) :
    9 * S (4 ^ k) (fun t => isHalt (fate k f p t)) ≤ 4 ^ k ∧
    4 ^ k ≤ 9 * S (4 ^ k) (fun t => isHalt (fate k f p t)) + 5 * S (4 ^ k) (fun t => isRun (fate k f p t)) ∧
    k * S (4 ^ k) (fun t => isRun (fate k f p t)) ≤ 4 ^ k * (4 * f + 14) := by
  have hB : 2 ≤ f + 2 := by omega
  have hf : f ≤ f + 2 := by omega
  have hP : (0 : Int) < 2 ^ (f + 2) := Int.pow_pos (by decide)
  have hv : val (f + 2) (.run .k3 f) = 2 ^ (f + 2) := rfl
  -- the value of an outcome lies between those of its kind
  have bd : ∀ t, 0 ≤ val (f + 2) (fate k f p t) - 9 * 2 ^ (f + 2) * isHalt (fate k f p t) ∧
      val (f + 2) (fate k f p t) ≤ 2 ^ (f + 2) * (9 * isHalt (fate k f p t) + 5 * isRun (fate k f p t)) := by
    intro t
    have hs := fate_side hB hf k p t
    cases h : fate k f p t with
    | halt => simp [val, isHalt, isRun]; omega
    | new => simp [val, isHalt, isRun]
    | run s g =>
      obtain ⟨h₁, h₂, h₃⟩ := hs s g h
      have h₄ : (0 : Int) < 2 ^ (f + 2 - g) := Int.pow_pos (by decide)
      have h₅ : (2 : Int) ^ (f + 2 - g) ≤ 2 ^ (f + 2) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show f + 2 - g ≤ f + 2 by omega)
        exact_mod_cast this
      cases s <;> simp only [val, isHalt, isRun] <;> try omega
      have h₆ := half (B := f + 2) (f := g - 1) (by have := h₂ (.inl rfl); omega)
      rw [show g - 1 + 1 = g by have := h₂ (.inl rfl); omega] at h₆
      have h₇ : (2 : Int) ^ (f + 2 - (g - 1)) ≤ 2 ^ (f + 2) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show f + 2 - (g - 1) ≤ f + 2 by omega)
        exact_mod_cast this
      omega
  refine ⟨?_, ?_, ?_⟩
  · have h := fate_le (k := k) hB hf (val_super 1 (.inl rfl)) p
    simp only [Int.one_mul, hv] at h
    have h' := S_mono (fun t => (Int.sub_nonneg.1 (bd t).1)) (4 ^ k)
    rw [S_mul] at h'
    refine Int.le_of_mul_le_mul_left ?_ hP
    have := Int.le_trans h' h
    grind
  · have h := fate_le (k := k) hB hf (val_super (-1) (.inr rfl)) p
    simp only [hv, S_mul] at h
    have h' := S_mono (fun t => (bd t).2) (4 ^ k)
    rw [S_mul, S_add, S_mul, S_mul] at h'
    refine Int.le_of_mul_le_mul_left ?_ hP
    grind
  · have h := fate_le (k := k) hB hf clock_super p
    have h' : S (4 ^ k) (fun t => (k : Int) * isRun (fate k f p t)) ≤ S (4 ^ k) (fun t => clock k 0 (fate k f p t)) := by
      apply S_mono
      intro t
      cases fate k f p t with
      | halt => simp [isRun, clock]
      | new => simp [isRun, clock]
      | run s g =>
        have : 0 ≤ len (.run s g) := by cases s <;> cases g <;> simp only [len] <;> omega
        simp only [isRun, clock]; omega
    rw [S_mul] at h'
    refine Int.le_trans h' (Int.le_trans h (Int.mul_le_mul_of_nonneg_left ?_ (Int.pow_nonneg (by decide))))
    cases f <;> simp only [clock, len] <;> omega

/-- Every start has halted, has reached the new counter, or is undecided. -/
theorem total (k f p : Nat) : S (4 ^ k) (fun t => isHalt (fate k f p t)) + S (4 ^ k) (fun t => isNew (fate k f p t)) +
    S (4 ^ k) (fun t => isRun (fate k f p t)) = 4 ^ k := by
  rw [← S_add, ← S_add, S_congr (h := fun _ => 1) (fun t => by cases fate k f p t <;> rfl), S_const]
  simp

theorem S_pos {g : Nat → Int} : ∀ {n}, 0 < S n g → ∃ t, t < n ∧ 0 < g t
  | 0, h => absurd h (by simp [S])
  | n + 1, h => by
    by_cases hn : 0 < g n
    · exact ⟨n, by omega, hn⟩
    · obtain ⟨t, ht, hg⟩ := S_pos (n := n) (g := g) (by simp only [S] at h; omega)
      exact ⟨t, by omega, hg⟩

/-- **Both endings occur for every counter**, within `20 f + 71` rounds, whatever the second number is. -/
theorem both (f p : Nat) : (∃ t, fate (20 * f + 71) f p t = .halt) ∧ ∃ t, fate (20 * f + 71) f p t = .new := by
  obtain ⟨h₁, h₂, h₃⟩ := share (20 * f + 71) f p
  have h₄ := total (20 * f + 71) f p
  have hN : (0 : Int) < 4 ^ (20 * f + 71) := Int.pow_pos (by decide)
  generalize (4 : Int) ^ (20 * f + 71) = N at *
  generalize hH : S (4 ^ (20 * f + 71)) (fun t => isHalt (fate (20 * f + 71) f p t)) = H at *
  generalize hW : S (4 ^ (20 * f + 71)) (fun t => isNew (fate (20 * f + 71) f p t)) = W at *
  generalize S (4 ^ (20 * f + 71)) (fun t => isRun (fate (20 * f + 71) f p t)) = U at *
  have hU : 5 * U < N := by
    have h₅ : ((20 * f + 71 : Nat) : Int) = 5 * (4 * f + 14) + 1 := by push_cast; omega
    rw [h₅] at h₃
    apply Classical.byContradiction
    intro hc
    have h₆ : (4 * (f : Int) + 14) * N ≤ (4 * f + 14) * (5 * U) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    grind
  constructor
  · obtain ⟨t, -, h⟩ := S_pos (by rw [hH]; omega)
    refine ⟨t, ?_⟩
    generalize fate (20 * f + 71) f p t = d at h
    cases d <;> simp [isHalt] at h; rfl
  · obtain ⟨t, -, h⟩ := S_pos (by rw [hW]; omega)
    refine ⟨t, ?_⟩
    generalize fate (20 * f + 71) f p t = d at h
    cases d <;> simp [isNew] at h; rfl

end H279.Ending
