import Reduction

/-!
# Many rounds at once

Write a round start as (n, c): `R n m` is (n, m + 1) and `Z k` is (k - 1, 0).  Then a round takes even n to
(3n/2 + 2, c + 2) and odd n to ((3n + 7)/2, c - 1), and it halts exactly at odd n with c = 0 (`nxt`).  Two more at the
start are three more at the end, so `k` rounds see only `n mod 2^k` and `c` (`go_shift`):

    go k n c = some (n', c')   implies   go k (n + 2^k b) c = some (n' + 3^k b, c').

`fast` makes `16 * 2^t` rounds by halving, `fast_sound` says that it agrees with `go`, and `no_halt_of_fast` gives the
time that passing these rounds takes (a round takes at least `(n/2)^2` steps).  The long evaluation is in
`RoundsLong.lean`.
-/

namespace H174634

open TM

/-- A round start as two numbers. -/
def Pt (n : Nat) : Nat → Config
  | 0 => enc (.z (n + 1))
  | m + 1 => enc (.r n m)

/-- One round; `none` when it halts. -/
def nxt (n c : Nat) : Option (Nat × Nat) :=
  if n % 2 = 0 then some (3 * (n / 2) + 2, c + 2)
  else if c = 0 then none else some (3 * (n / 2) + 5, c - 1)

theorem nxt_reaches {n c n' c' : Nat} (h : nxt n c = some (n', c')) : Reaches (Pt n c) (Pt n' c') := by
  unfold nxt at h
  split at h
  · next h0 =>
    cases h
    obtain ⟨p, rfl⟩ : ∃ p, n = 2 * p := ⟨n / 2, by omega⟩
    rw [Nat.mul_div_cancel_left p (by decide)]
    cases c with
    | zero => exact round_zodd p
    | succ m => exact round_even p m
  · next h0 =>
    split at h
    · cases h
    · next hc =>
      cases h
      obtain ⟨p, rfl⟩ : ∃ p, n = 2 * p + 1 := ⟨n / 2, by omega⟩
      rw [show (2 * p + 1) / 2 = p by omega]
      match c, hc with
      | 1, _ => exact round_odd0 p
      | m + 2, _ => exact round_odd p m

theorem nxt_shift {n c n' c' : Nat} (h : nxt n c = some (n', c')) (b : Nat) :
    nxt (n + 2 * b) c = some (n' + 3 * b, c') := by
  have hr : (n + 2 * b) % 2 = n % 2 := by omega
  have hq : (n + 2 * b) / 2 = n / 2 + b := by omega
  unfold nxt at h ⊢
  rw [hr, hq]
  split at h
  · next h0 => cases h; rw [ite_eq_left h0]; congr 2; omega
  · next h0 =>
    rw [ite_eq_right h0]
    split at h
    · cases h
    · next hc => cases h; rw [ite_eq_right hc]; congr 2; omega

/-- `k` rounds, front to back. -/
def go : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, n, c => some (n, c)
  | k + 1, n, c =>
    match nxt n c with
    | some (n', c') => go k n' c'
    | none => none

theorem go_add : ∀ (i j n c : Nat) {n' c' : Nat}, go i n c = some (n', c') → go (i + j) n c = go j n' c'
  | 0, j, n, c, n', c', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Nat.zero_add]
  | i + 1, j, n, c, n', c', h => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    simp only [go] at h ⊢
    split at h
    · next n₁ c₁ h₁ => exact go_add i j n₁ c₁ h
    · cases h

/-- **`k` rounds see only `n mod 2^k` and `c`.** -/
theorem go_shift : ∀ (k n c b : Nat) {n' c' : Nat}, go k n c = some (n', c') →
    go k (n + 2 ^ k * b) c = some (n' + 3 ^ k * b, c')
  | 0, n, c, b, n', c', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h ⊢
    omega
  | k + 1, n, c, b, n', c', h => by
    simp only [go] at h ⊢
    split at h
    · next n₁ c₁ h₁ =>
      have h₂ := nxt_shift h₁ (2 ^ k * b)
      rw [show 2 * (2 ^ k * b) = 2 ^ (k + 1) * b by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc],
        show 3 * (2 ^ k * b) = 2 ^ k * (3 * b) by rw [Nat.mul_left_comm]] at h₂
      rw [h₂, show 3 ^ (k + 1) * b = 3 ^ k * (3 * b) by rw [Nat.pow_succ, Nat.mul_assoc]]
      exact go_shift k n₁ c₁ (3 * b) h
    · cases h

/-- The rounds of `go` are runs of the machine. -/
theorem go_reach : ∀ (k n c : Nat) {n' c' : Nat}, go k n c = some (n', c') → Run (Pt n c) (Pt n' c')
  | 0, n, c, n', c', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, rfl⟩
  | k + 1, n, c, n', c', h => by
    simp only [go] at h
    split at h
    · next n₁ c₁ h₁ =>
      obtain ⟨t, ht⟩ := (nxt_reaches h₁).run (go_reach k n₁ c₁ h)
      exact ⟨_, ht⟩
    · cases h

/-! ## Halving -/

/-- The number of rounds of a block, from the powers of 3 it uses. -/
def size : List Nat → Nat
  | [] => 16
  | _ :: ps => 2 * size ps

def Good : List Nat → Prop
  | [] => True
  | p :: ps => p = 3 ^ size ps ∧ Good ps

/-- Do `g`, which makes `s` rounds, on `n` reduced mod `2^s`, and put the rest back on; `p` is `3^s`. -/
@[inline] def low (g : Nat → Nat → Option (Nat × Nat)) (s p n c : Nat) : Option (Nat × Nat) :=
  match g (n % 2 ^ s) c with
  | some (n', c') => some (n' + p * (n >>> s), c')
  | none => none

/-- `size ps` rounds. -/
def fast : List Nat → Nat → Nat → Option (Nat × Nat)
  | [], n, c => go 16 n c
  | p :: ps, n, c =>
    match low (fast ps) (size ps) p n c with
    | some (n', c') => low (fast ps) (size ps) p n' c'
    | none => none

theorem low_sound {s p : Nat} (hp : p = 3 ^ s) {g : Nat → Nat → Option (Nat × Nat)}
    (hg : ∀ n c n' c', g n c = some (n', c') → go s n c = some (n', c')) {n c n' c' : Nat}
    (h : low g s p n c = some (n', c')) : go s n c = some (n', c') := by
  simp only [low] at h
  split at h
  · next n₁ c₁ hl =>
    cases h
    have h₁ := go_shift s _ c (n / 2 ^ s) (hg _ _ _ _ hl)
    rwa [Nat.mod_add_div, ← hp, ← Nat.shiftRight_eq_div_pow] at h₁
  · cases h

/-- **`fast` makes `size ps` rounds.** -/
theorem fast_sound : ∀ (ps : List Nat), Good ps → ∀ (n c n' c' : Nat), fast ps n c = some (n', c') →
    go (size ps) n c = some (n', c')
  | [], _, _, _, _, _, h => h
  | p :: ps, ⟨hp, hps⟩, n, c, n', c', h => by
    simp only [fast] at h
    split at h
    · next n₁ c₁ hl =>
      have h₁ := low_sound hp (fast_sound ps hps) hl
      have h₂ := low_sound hp (fast_sound ps hps) h
      rw [size, Nat.two_mul, go_add _ _ n c h₁]
      exact h₂
    · cases h

/-- The powers of 3 for `16 * 2^t` rounds, and the next one. -/
def powers : Nat → List Nat × Nat
  | 0 => ([], 3 ^ 16)
  | t + 1 => let r := powers t; (r.2 :: r.1, r.2 * r.2)

theorem powers_good : ∀ t, Good (powers t).1 ∧ (powers t).2 = 3 ^ size (powers t).1 ∧ size (powers t).1 = 16 * 2 ^ t
  | 0 => ⟨trivial, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨h₁, h₂, h₃⟩ := powers_good t
    refine ⟨⟨h₂, h₁⟩, ?_, ?_⟩
    · simp only [powers, size]; rw [h₂, ← Nat.pow_add, Nat.two_mul]
    · simp only [powers, size]; rw [h₃, Nat.pow_succ]; omega

/-! ## Time -/

theorem pass_time (T : Tape) : ∀ i k j, ∃ t c, i * (i + k) ≤ t ∧ steps t (X k (j + 2 * i) T) = some c
  | 0, k, j => ⟨0, _, by omega, rfl⟩
  | i + 1, k, j => by
    obtain ⟨t, c, ht, h⟩ := pass_time T i (k + 3) j
    have h₁ : steps (4 * k + 22) (X k (j + 2 * i + 2) T) = some (X (k + 3) (j + 2 * i) T) :=
      (pass (j + 2 * i) k T).trans (by simp only [X, rep_succ, app_cons, app_nil, rot01])
    refine ⟨4 * k + 22 + t, c, ?_, steps_seq _ h₁ h⟩
    have e₁ : (i + 1) * (i + 1 + k) = i * (i + (k + 3)) + 1 + k - i := by
      have : i * (i + (k + 3)) = i * (i + k) + 3 * i := by rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_comm i 3]
      have : (i + 1) * (i + 1 + k) = i * (i + k) + i + (i + 1 + k) := by
        rw [Nat.add_mul, show i + 1 + k = (i + k) + 1 by omega, Nat.mul_add]; omega
      omega
    omega

/-- A round takes at least `(n/2)^2` steps. -/
theorem round_time (n c : Nat) : ∃ t d, n / 2 * (n / 2) ≤ t ∧ steps t (Pt n c) = some d := by
  have key : ∀ q T, ∃ t d, q / 2 * (q / 2) ≤ t ∧ steps t (Rs q T) = some d := by
    intro q T
    obtain ⟨u, hu⟩ := start q T
    obtain ⟨t, d, ht, h⟩ := pass_time T (q / 2) 1 (q % 2)
    rw [show q % 2 + 2 * (q / 2) = q by omega] at h
    refine ⟨u + 1 + t, d, ?_, steps_seq _ hu h⟩
    rw [Nat.mul_add] at ht
    omega
  cases c with
  | zero =>
    obtain ⟨t, d, ht, h⟩ := key (n + 1) blank
    exact ⟨t, d, Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) ht, h⟩
  | succ m => exact key n (Ct m)

/-- `16 * 2^t` rounds from blank tape pass, the counter is then at least `C`, and the next round takes at least `N`
steps. -/
def passes (t C N : Nat) : Bool :=
  match fast (powers t).1 0 0 with
  | some (n, c) => let k := n / 2; decide (C ≤ c) && decide (N ≤ k * k)
  | none => false

theorem no_halt_of_fast {t C N : Nat} (h : passes t C N = true) :
    (∃ n c, go (16 * 2 ^ t) 0 0 = some (n, c) ∧ C ≤ c) ∧ ∃ d, steps N init = some d := by
  unfold passes at h
  split at h
  · next n c hf =>
    rw [Bool.and_eq_true] at h
    have hC := of_decide_eq_true h.1
    have hN := of_decide_eq_true h.2
    obtain ⟨h₁, -, h₃⟩ := powers_good t
    have hg := fast_sound _ h₁ 0 0 n c hf
    rw [h₃] at hg
    refine ⟨⟨n, c, hg, hC⟩, ?_⟩
    obtain ⟨u, hu⟩ := go_reach _ 0 0 hg
    obtain ⟨w, d, hw, hd⟩ := round_time n c
    have h₄ := steps_seq _ (steps_seq _ start_blank hu) hd
    obtain ⟨r, hr⟩ : ∃ r, 10 + u + w = N + r := ⟨10 + u + w - N, by omega⟩
    rw [hr] at h₄
    exact TM.steps_le trans h₄
  · cases h

/-- 2,048 rounds by the kernel: no halt in the first `10^700` steps. -/
theorem no_halt_kernel : ∃ d, steps (10 ^ 700) init = some d :=
  (no_halt_of_fast (t := 7) (C := 0) (by decide +kernel)).2

end H174634
