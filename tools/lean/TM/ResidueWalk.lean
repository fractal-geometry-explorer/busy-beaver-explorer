/-!
# Walks steered by the remainders of a growing number, many rounds at once

Some machines run in rounds on a number `n` and a counter `c`: with `r = n mod q`,

    (n, c) ↦ (p (n / q) + A r, g r c),      and a halt when `g r c = none`

(`Walk`): the number grows like `(p/q)^k` and its remainders move the counter up and down.  The Collatz-like map of
Antihydra, `n ↦ ⌊3n/2⌋` with a counter, is of this kind.

* `go_shift`: `k` rounds see only `n mod q^k` and `c`; `q^k b` more in `n` at the start are `p^k b` more at the end.
  So `fast` makes `16 · 2^t` rounds by halving, on numbers reduced to the digits that matter (`fast_sound`).
* `go_safe`: if a round takes at most 1 from the counter and halts only at 0, a counter `c` is good for `c` more
  rounds.  With `go_grow` (the number grows at least like `(p/q)^k`) this turns a long run into a longer one:
  `far_sound` gives the rounds made, the rounds that are safe after them, and the size of the number at the end.

Used by 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA and 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC.  The halving method is
that of `lean/RoundsFast.lean` of 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA, here for every walk of the kind.
-/

namespace TM.ResidueWalk

/-- A walk: the number is divided by `q` and multiplied by `p`; `A` and `g` are looked up by the remainder. -/
structure Walk where
  q : Nat
  p : Nat
  A : Nat → Nat
  g : Nat → Nat → Option Nat
  hq : 0 < q

variable (W : Walk)

/-- One round; `none` when it halts. -/
@[inline] def Walk.nxt (W : Walk) (n c : Nat) : Option (Nat × Nat) :=
  match W.g (n % W.q) c with
  | some c' => some (W.p * (n / W.q) + W.A (n % W.q), c')
  | none => none

/-- `k` rounds, front to back. -/
@[specialize W] def go (W : Walk) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, n, c => some (n, c)
  | k + 1, n, c =>
    match W.nxt n c with
    | some (n', c') => go W k n' c'
    | none => none

theorem nxt_shift {n c n' c' : Nat} (h : W.nxt n c = some (n', c')) (b : Nat) :
    W.nxt (n + W.q * b) c = some (n' + W.p * b, c') := by
  unfold Walk.nxt at h ⊢
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ W.hq]
  split at h
  · cases h
    simp only [Nat.mul_add, Option.some.injEq, Prod.mk.injEq, and_true]
    omega
  · cases h

theorem go_add : ∀ (i j n c : Nat) {n' c' : Nat}, go W i n c = some (n', c') → go W (i + j) n c = go W j n' c'
  | 0, j, n, c, n', c', h => by cases h; rw [Nat.zero_add]
  | i + 1, j, n, c, n', c', h => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    simp only [go] at h ⊢
    split at h
    · next n₁ c₁ h₁ => exact go_add i j n₁ c₁ h
    · cases h

/-- **`k` rounds see only `n mod q^k` and `c`.** -/
theorem go_shift : ∀ (k n c b : Nat) {n' c' : Nat}, go W k n c = some (n', c') →
    go W k (n + W.q ^ k * b) c = some (n' + W.p ^ k * b, c')
  | 0, n, c, b, n', c', h => by cases h; simp only [go, Nat.pow_zero, Nat.one_mul]
  | k + 1, n, c, b, n', c', h => by
    simp only [go] at h ⊢
    split at h
    · next n₁ c₁ h₁ =>
      have h₂ := nxt_shift W h₁ (W.q ^ k * b)
      rw [show W.q * (W.q ^ k * b) = W.q ^ (k + 1) * b by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm],
        Nat.mul_left_comm] at h₂
      rw [h₂, show W.p ^ (k + 1) * b = W.p ^ k * (W.p * b) by rw [Nat.pow_succ, Nat.mul_assoc]]
      exact go_shift k n₁ c₁ (W.p * b) h
    · cases h

/-! ## Halving -/

/-- The number of rounds of a block, from the entries `(s, q^s, p^s)` it uses. -/
def size : List (Nat × Nat × Nat) → Nat
  | [] => 16
  | _ :: ps => 2 * size ps

def Good : List (Nat × Nat × Nat) → Prop
  | [] => True
  | x :: ps => x.1 = size ps ∧ x.2.1 = W.q ^ size ps ∧ x.2.2 = W.p ^ size ps ∧ Good ps

/-- Quotient and remainder by `Q = q^s`, by shifts when `q = 2`. -/
@[inline] def cut (q s Q n : Nat) : Nat × Nat :=
  if q = 2 then (n >>> s, n &&& (Q - 1)) else let d := n / Q; (d, n - Q * d)

theorem cut_eq {q s Q n : Nat} (hQ : Q = q ^ s) : cut q s Q n = (n / Q, n % Q) := by
  unfold cut
  split
  · next h => subst h; rw [hQ, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  · have := Nat.div_add_mod n Q
    simp only [Prod.mk.injEq, true_and]
    omega

/-- Do `f`, which makes `s` rounds, on `n` reduced mod `Q = q^s`, and put the rest back on; `P = p^s`. -/
@[inline] def low (f : Nat → Nat → Option (Nat × Nat)) (q s Q P n c : Nat) : Option (Nat × Nat) :=
  let x := cut q s Q n
  match f x.2 c with
  | some (n', c') => some (n' + P * x.1, c')
  | none => none

/-- `size ps` rounds. -/
@[specialize W] def fast (W : Walk) : List (Nat × Nat × Nat) → Nat → Nat → Option (Nat × Nat)
  | [], n, c => go W 16 n c
  | x :: ps, n, c =>
    match low (fast W ps) W.q x.1 x.2.1 x.2.2 n c with
    | some (n', c') => low (fast W ps) W.q x.1 x.2.1 x.2.2 n' c'
    | none => none

theorem low_sound {s Q P : Nat} (hQ : Q = W.q ^ s) (hP : P = W.p ^ s) {f : Nat → Nat → Option (Nat × Nat)}
    (hf : ∀ n c n' c', f n c = some (n', c') → go W s n c = some (n', c')) {n c n' c' : Nat}
    (h : low f W.q s Q P n c = some (n', c')) : go W s n c = some (n', c') := by
  simp only [low, cut_eq hQ] at h
  split at h
  · next n₁ c₁ hl =>
    cases h
    have h₁ := go_shift W s _ c (n / Q) (hf _ _ _ _ hl)
    rwa [← hQ, ← hP, Nat.mod_add_div] at h₁
  · cases h

/-- **`fast` makes `size ps` rounds.** -/
theorem fast_sound : ∀ (ps : List (Nat × Nat × Nat)), Good W ps → ∀ (n c n' c' : Nat), fast W ps n c = some (n', c') →
    go W (size ps) n c = some (n', c')
  | [], _, _, _, _, _, h => h
  | x :: ps, ⟨hs, hQ, hP, hps⟩, n, c, n', c', h => by
    simp only [fast, hs] at h
    split at h
    · next n₁ c₁ hl =>
      have h₁ := low_sound W hQ hP (fast_sound ps hps) hl
      have h₂ := low_sound W hQ hP (fast_sound ps hps) h
      rw [size, Nat.two_mul, go_add W _ _ n c h₁]
      exact h₂
    · cases h

/-- The powers for `16 * 2^t` rounds, and the next ones. -/
def powers : Nat → List (Nat × Nat × Nat) × Nat × Nat × Nat
  | 0 => ([], 16, W.q ^ 16, W.p ^ 16)
  | t + 1 => let r := powers t; (r.2 :: r.1, 2 * r.2.1, r.2.2.1 * r.2.2.1, r.2.2.2 * r.2.2.2)

theorem powers_good : ∀ t, Good W (powers W t).1 ∧ (powers W t).2.1 = size (powers W t).1 ∧
    (powers W t).2.2.1 = W.q ^ size (powers W t).1 ∧ (powers W t).2.2.2 = W.p ^ size (powers W t).1 ∧ size (powers W t).1 = 16 * 2 ^ t
  | 0 => ⟨trivial, rfl, rfl, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨h₁, h₀, h₂, h₃, h₄⟩ := powers_good t
    refine ⟨⟨h₀, h₂, h₃, h₁⟩, ?_, ?_, ?_, ?_⟩
    · simp only [powers, size]; rw [h₀]
    · simp only [powers, size]; rw [h₂, ← Nat.pow_add, Nat.two_mul]
    · simp only [powers, size]; rw [h₃, ← Nat.pow_add, Nat.two_mul]
    · simp only [powers, size]; rw [h₄, Nat.pow_succ]; omega

/-! ## A counter `c` is good for `c` more rounds -/

/-- A round takes at most 1 from the counter, and halts only at 0. -/
def Slow : Prop := ∀ r c, 1 ≤ c → ∃ c', W.g r c = some c' ∧ c ≤ c' + 1

theorem go_safe (hs : Slow W) : ∀ k n c, k ≤ c → ∃ n' c', go W k n c = some (n', c') ∧ c ≤ c' + k
  | 0, n, c, _ => ⟨n, c, rfl, by omega⟩
  | k + 1, n, c, h => by
    obtain ⟨c₁, h₁, h₂⟩ := hs (n % W.q) c (by omega)
    obtain ⟨n', c', h₃, h₄⟩ := go_safe hs k (W.p * (n / W.q) + W.A (n % W.q)) c₁ (by omega)
    refine ⟨n', c', ?_, by omega⟩
    simp only [go, Walk.nxt, h₁]
    exact h₃

/-- The number does not fall behind `(p/q)^k n`. -/
theorem go_grow (hA : ∀ r, r < W.q → W.p * r ≤ W.q * W.A r) : ∀ k n c {n' c' : Nat}, go W k n c = some (n', c') →
    W.p ^ k * n ≤ W.q ^ k * n'
  | 0, n, c, n', c', h => by cases h; exact Nat.le_refl _
  | k + 1, n, c, n', c', h => by
    simp only [go] at h
    split at h
    · next n₁ c₁ h₁ =>
      have ih := go_grow hA k n₁ c₁ h
      have h₂ : W.p * n ≤ W.q * n₁ := by
        unfold Walk.nxt at h₁
        split at h₁
        · cases h₁
          have := hA (n % W.q) (Nat.mod_lt _ W.hq)
          have e : W.p * n = W.q * (W.p * (n / W.q)) + W.p * (n % W.q) := by
            rw [Nat.mul_left_comm, ← Nat.mul_add, Nat.div_add_mod]
          rw [e, Nat.mul_add]
          exact Nat.add_le_add_left this _
        · cases h₁
      calc W.p ^ (k + 1) * n = W.p ^ k * (W.p * n) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ W.p ^ k * (W.q * n₁) := Nat.mul_le_mul_left _ h₂
        _ = W.q * (W.p ^ k * n₁) := Nat.mul_left_comm _ _ _
        _ ≤ W.q * (W.q ^ k * n') := Nat.mul_le_mul_left _ ih
        _ = W.q ^ (k + 1) * n' := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
    · cases h

/-- With `2^a q^b ≤ p^b`, `b i` rounds multiply the number by at least `2^(a i)`. -/
theorem go_grow_two (hA : ∀ r, r < W.q → W.p * r ≤ W.q * W.A r) {a b : Nat} (hab : 2 ^ a * W.q ^ b ≤ W.p ^ b)
    (i : Nat) {n c n' c' : Nat} (h : go W (b * i) n c = some (n', c')) : 2 ^ (a * i) * n ≤ n' := by
  have h₁ := go_grow W hA _ n c h
  have h₂ : 2 ^ (a * i) * W.q ^ (b * i) ≤ W.p ^ (b * i) := by
    rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hab i
  have h₃ : 0 < W.q ^ (b * i) := Nat.pow_pos W.hq
  refine Nat.le_of_mul_le_mul_left ?_ h₃
  calc W.q ^ (b * i) * (2 ^ (a * i) * n) = 2 ^ (a * i) * W.q ^ (b * i) * n := by
        rw [← Nat.mul_assoc, Nat.mul_comm (W.q ^ (b * i))]
    _ ≤ W.p ^ (b * i) * n := Nat.mul_le_mul_right _ h₂
    _ ≤ _ := h₁

/-! ## A long run -/

/-- `16 * 2^t` rounds from `(n, c)` pass; then the counter is at least `C` and the number at least `2^E`. -/
@[specialize W] def far (W : Walk) (t n c C E : Nat) : Bool :=
  match fast W (powers W t).1 n c with
  | some (n', c') => decide (C ≤ c') && decide (0 < n') && decide (E ≤ n'.log2)
  | none => false

/-- **What a long run proves**: after `16 * 2^t` rounds, `b i < C` more rounds pass, and the number is then at least
`2^(a i + E)`. -/
theorem far_sound (hs : Slow W) (hA : ∀ r, r < W.q → W.p * r ≤ W.q * W.A r) {a b : Nat}
    (hab : 2 ^ a * W.q ^ b ≤ W.p ^ b) {t n c C E : Nat} (h : far W t n c C E = true) (i : Nat) (hi : b * i < C) :
    ∃ n' c', 1 ≤ c' ∧ go W (16 * 2 ^ t + b * i) n c = some (n', c') ∧ 2 ^ (a * i + E) ≤ n' := by
  unfold far at h
  split at h
  · next n₁ c₁ hf =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h₁, _, _, _, h₄⟩ := powers_good W t
    have hg := fast_sound W _ h₁ n c _ _ hf
    rw [h₄] at hg
    obtain ⟨n', c', h₅, h₈⟩ := go_safe W hs (b * i) n₁ c₁ (by omega)
    refine ⟨n', c', by omega, by rw [go_add W _ _ n c hg]; exact h₅, ?_⟩
    have h₆ := go_grow_two W hA hab i h₅
    have h₇ := (Nat.le_log2 (by omega)).1 h.2
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h₇) h₆
  · cases h

end TM.ResidueWalk
