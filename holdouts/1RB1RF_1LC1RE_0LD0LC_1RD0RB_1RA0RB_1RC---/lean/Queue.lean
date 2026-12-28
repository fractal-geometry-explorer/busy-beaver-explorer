import RoundMapCheck
import TM.GapQueueLong

/-!
# The round map of `RoundMap.lean` on a queue of gaps

A round (`rnd`) reads a few low digits of `v`, drops them, subtracts a small number and puts one new digit 1 on top.  That is
what `TM/GapQueue.lean` is for: `loc` is a round on a window of low digits, `loc_sound` says that it is the machine's
round whatever stands above the window, and a round then costs a few operations however long `v` is.

Now and then the subtraction borrows and leaves a long run of equal gaps, which a later round reads (about a sixth of `v` at once).  `walk` does such a run
in one go (`many_pairs`).  If `loc` cannot do a round, `next` puts the whole number together, does the round with `rnd`, and starts a new queue (`whole`).

`runs_of_far`: if `k` rounds lead to a state with top digit at `n + 1` or higher, the machine makes `2^n` steps from blank
tape without halting.
-/

namespace H152797

namespace RoundMap

open TM TM.GapQueue

/-! ### Many equal gaps at once

Behind a digit 0 without a gap (`cons false (rc X)`), two equal gaps `0^i 1`, `i = 2 j`, at the low end of `X` bring the same situation back.  So a run of
`2 k` such gaps is done at once.  The numbers after it are computed by `walk` and checked against the two equations `X_closed` and `D_closed`. -/

/-- The left counter's deficit after two gaps. -/
def dstep (j D : Nat) : Nat :=
  (2 * ((2 * (D + (2 ^ (2 * j + 1) - 1)) + 1) * 2 ^ (3 * j) + (2 ^ (2 * j + 1) - 2)) + 1) * 2 ^ (3 * j + 1) - 1

/-- The deficit after `2 k` gaps. -/
def Dr (j : Nat) : Nat → Nat → Nat
  | 0, D => D
  | k + 1, D => Dr j k (dstep j D)

/-- The number with `2 k` gaps below `M`. -/
def Xr (j M : Nat) : Nat → Nat
  | 0 => M
  | k + 1 => (2 * ((2 * Xr j M k + 1) * 2 ^ (2 * j)) + 1) * 2 ^ (2 * j)

theorem dstep_eq (j D : Nat) : dstep j D = 2 ^ (6 * j + 3) * D + dstep j 0 := by
  unfold dstep
  have hs := Nat.two_pow_pos (3 * j)
  have e : 2 ^ (6 * j + 3) = 8 * (2 ^ (3 * j) * 2 ^ (3 * j)) := by
    rw [← Nat.pow_add, show 6 * j + 3 = 3 + (3 * j + 3 * j) by omega, Nat.pow_add]
  rw [e, pow_succ' (3 * j)]
  generalize 2 ^ (2 * j + 1) - 1 = b
  generalize 2 ^ (2 * j + 1) - 2 = b'
  generalize 2 ^ (3 * j) = S at *
  have h : (2 * ((2 * (D + b) + 1) * S + b') + 1) * (2 * S) = 8 * (S * S) * D + (2 * ((2 * (0 + b) + 1) * S + b') + 1) * (2 * S) := by
    grind
  have h2 : 0 < (2 * ((2 * (0 + b) + 1) * S + b') + 1) * (2 * S) := Nat.mul_pos (by omega) (by omega)
  omega

theorem D_closed (j Q : Nat) (hQ : 2 ^ (6 * j + 3) = Q + 1) : ∀ k D,
    Dr j k D * Q + dstep j 0 = 2 ^ ((6 * j + 3) * k) * (D * Q + dstep j 0)
  | 0, D => by simp [Dr]
  | k + 1, D => by
    rw [Dr, D_closed j Q hQ k, dstep_eq j D, hQ, Nat.mul_succ, Nat.pow_add, hQ]
    grind

theorem X_closed (j M B : Nat) (hB : 2 * 2 ^ (2 * j) = B + 1) : ∀ k,
    Xr j M k * B + 2 ^ (2 * j) = 2 ^ ((4 * j + 2) * k) * (M * B + 2 ^ (2 * j))
  | 0 => by simp [Xr]
  | k + 1 => by
    have ih := X_closed j M B hB k
    have e : 2 ^ (4 * j + 2) = 4 * (2 ^ (2 * j) * 2 ^ (2 * j)) := by
      rw [← Nat.pow_add, show 4 * j + 2 = 2 + (2 * j + 2 * j) by omega, Nat.pow_add]
    rw [Xr, Nat.mul_succ, Nat.pow_add, Nat.mul_right_comm (2 ^ ((4 * j + 2) * k)), ← ih, e]
    grind

theorem pair_room (j len D : Nat) (h : D + 2 ^ (2 * j + 1) ≤ 2 ^ len) :
    (2 * (D + (2 ^ (2 * j + 1) - 1)) + 1) * 2 ^ (3 * j) + (2 ^ (2 * j + 1) - 2) < 2 ^ (len + 1 + 3 * j) ∧
      dstep j D + 2 ^ (2 * j + 1) ≤ 2 ^ (len + (6 * j + 3)) := by
  have hb := Nat.two_pow_pos (2 * j + 1)
  have hS : 2 ^ (2 * j + 1) ≤ 2 ^ (3 * j) + 1 := by
    rcases j with _ | j
    · decide
    · exact Nat.le_succ_of_le (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 := le_push (3 * j) (show D + (2 ^ (2 * j + 1) - 1) < 2 ^ len by omega)
  have h2 : (2 * (D + (2 ^ (2 * j + 1) - 1)) + 1) * 2 ^ (3 * j) + (2 ^ (2 * j + 1) - 2) < 2 ^ (len + 1 + 3 * j) := by omega
  refine ⟨h2, ?_⟩
  have h3 := le_push (3 * j + 1) h2
  rw [show len + 1 + 3 * j + 1 + (3 * j + 1) = len + (6 * j + 3) by omega] at h3
  unfold dstep
  have := pow_succ' (3 * j)
  omega

/-- Two gaps `0^(2 j) 1`. -/
theorem pair (j len D X : Nat) (h : D + 2 ^ (2 * j + 1) ≤ 2 ^ len) :
    ReachN 0 (BC len (2 ^ len - 1 - D) (cons false (rc ((2 * ((2 * X + 1) * 2 ^ (2 * j)) + 1) * 2 ^ (2 * j)))))
        (BC (len + (6 * j + 3)) (2 ^ (len + (6 * j + 3)) - 1 - dstep j D) (cons false (rc X))) := by
  have hb := Nat.two_pow_pos (2 * j + 1)
  obtain ⟨r2', -⟩ := pair_room j len D h
  rw [gp0_zero]
  have g1 := fill len D (2 * j) ((2 * X + 1) * 2 ^ (2 * j)) false 0 (by omega) (by omega)
  have g2 := r1 j (Lw len (2 ^ len - 1 - (D + (2 ^ (2 * j + 1) - 1)))) (rc ((2 * X + 1) * 2 ^ (2 * j)))
  rw [← Lw_push len _ (3 * j) (by omega), gp1_one] at g2
  rw [Nat.sub_zero] at g1
  have g4 := fill (len + 1 + 3 * j) ((2 * (D + (2 ^ (2 * j + 1) - 1)) + 1) * 2 ^ (3 * j)) (2 * j) X true 1 (by omega) (by omega)
  rw [show 2 ^ (2 * j + 1) - 1 - 1 = 2 ^ (2 * j + 1) - 2 by omega] at g4
  have g5 := r34 j (Lw (len + 1 + 3 * j) (2 ^ (len + 1 + 3 * j) - 1 -
    ((2 * (D + (2 ^ (2 * j + 1) - 1)) + 1) * 2 ^ (3 * j) + (2 ^ (2 * j + 1) - 2)))) (rc X)
  rw [← Lw_pushz _ _ (3 * j + 1) r2'] at g5
  have e : 2 ^ (len + (6 * j + 3)) - 1 - dstep j D = 2 ^ (len + 1 + 3 * j + 1 + (3 * j + 1))
      - (2 * ((2 * (D + (2 ^ (2 * j + 1) - 1)) + 1) * 2 ^ (3 * j) + (2 ^ (2 * j + 1) - 2)) + 1) * 2 ^ (3 * j + 1) := by
    unfold dstep
    rw [show len + 1 + 3 * j + 1 + (3 * j + 1) = len + (6 * j + 3) by omega]
    have := Nat.mul_pos (show 0 < 2 * ((2 * (D + (2 ^ (2 * j + 1) - 1)) + 1) * 2 ^ (3 * j) + (2 ^ (2 * j + 1) - 2)) + 1 by omega)
      (Nat.two_pow_pos (3 * j + 1))
    omega
  rw [e, show len + (6 * j + 3) = len + 1 + 3 * j + 1 + (3 * j + 1) by omega]
  exact (((g1.trans' (reachN_of (n := 0) g2 (by omega))).trans' g4).trans' (reachN_of (n := 0) g5 (by omega))).mono (Nat.zero_le _)

/-- `2 k` gaps `0^(2 j) 1`. -/
theorem many_pairs (j M : Nat) : ∀ (k len D : Nat), D + 2 ^ (2 * j + 1) ≤ 2 ^ len →
    ReachN 0 (BC len (2 ^ len - 1 - D) (cons false (rc (Xr j M k))))
        (BC (len + (6 * j + 3) * k) (2 ^ (len + (6 * j + 3) * k) - 1 - Dr j k D) (cons false (rc M))) ∧
      Dr j k D + 2 ^ (2 * j + 1) ≤ 2 ^ (len + (6 * j + 3) * k)
  | 0, len, D, h => ⟨⟨0, by omega, rfl⟩, h⟩
  | k + 1, len, D, h => by
    obtain ⟨h1, h2⟩ := many_pairs j M k (len + (6 * j + 3)) (dstep j D) (pair_room j len D h).2
    rw [show len + (6 * j + 3) + (6 * j + 3) * k = len + (6 * j + 3) * (k + 1) by rw [Nat.mul_succ]; omega] at h1 h2
    exact ⟨((pair j len D _ h).trans' h1).mono (Nat.zero_le _), h2⟩

/-- `go` on a window of `L` digits (`L₀` before the round), before `x` is split; the left counter is `a` digits longer than
at the start of the round and has deficit `D`. -/
def walk (L₀ : Nat) : Nat → Bool → Nat → Nat → Nat → Nat → Nat → Loc Unit
  | 0, _, _, _, _, _, _ => .no
  | f + 1, p, c, a, D, L, x =>
    if p = false ∧ c = 0 ∧ low0 x % 2 = 0 ∧ (x ^^^ (x >>> (low0 x + 1))) % 2 ^ (8 * (low0 x + 1)) = 0 then
      let j := low0 x / 2
      let k := low0 (x ^^^ (x >>> (2 * j + 1))) / (4 * j + 2)
      let y := x >>> ((4 * j + 2) * k)
      let B := 2 * 2 ^ (2 * j) - 1
      let Q := 2 ^ (6 * j + 3) - 1
      let E := (D <<< ((6 * j + 3) * k)) + dstep j 0 * ((1 <<< ((6 * j + 3) * k)) - 1) / Q
      if x * B + 2 ^ (2 * j) = (y * B + 2 ^ (2 * j)) <<< ((4 * j + 2) * k) ∧
          E * Q + dstep j 0 = (D * Q + dstep j 0) <<< ((6 * j + 3) * k) ∧
          1 ≤ k ∧ (4 * j + 2) * k < L ∧ y < 2 ^ (L - (4 * j + 2) * k) ∧ 2 * (D + 2 ^ (2 * j + 1)) ≤ 2 ^ (L₀ + a) then
        walk L₀ f false 0 (a + (6 * j + 3) * k) E (L - (4 * j + 2) * k) y
      else .no
    else
    let i := low0 x
    let m := x >>> (i + 1)
    let L₁ := L - (i + 1)
    let D := 2 * (D + (2 ^ (i + 1) - 1 - c)) + 1
    if i < L ∧ (2 * m + 1) <<< i = x ∧ D < 2 ^ (L₀ + a) then
      if p then
        if i % 2 = 0 then
          walk L₀ f false 0 (a + 1 + (3 * (i / 2) + 1)) (D <<< (3 * (i / 2) + 1) - 1) L₁ m
        else
          let v := D <<< (3 * (i / 2) + 3)
          if v + 1 ≤ m then .ok () (a + 1 + (3 * (i / 2) + 3)) L₁ (m - (v + 1)) else .no
      else
        if i % 2 = 0 then walk L₀ f true 1 (a + 1 + 3 * (i / 2)) (D <<< (3 * (i / 2))) L₁ m
        else walk L₀ f false 0 (a + 1 + (3 * (i / 2) + 2)) (D <<< (3 * (i / 2) + 2)) L₁ m
    else .no

def loc (_ : Unit) (L w : Nat) : Loc Unit := if w + 1 < 2 ^ L then walk L 1000 false 1 0 0 L (w + 1) else .no

theorem above {i L m w : Nat} (Y : Nat) (hi : i < L) (e : (2 * m + 1) * 2 ^ i = w) :
    w + 2 ^ L * Y = (2 * (m + 2 ^ (L - (i + 1)) * Y) + 1) * 2 ^ i := by
  rw [← e, show 2 ^ L = 2 * 2 ^ (L - (i + 1)) * 2 ^ i by rw [← pow_succ', ← Nat.pow_add]; congr 1; omega]
  grind

theorem walk_ok (L₀ n : Nat) (hn : L₀ ≤ n + 1) (Y : Nat) : ∀ (f : Nat) (p : Bool) (c a D L x : Nat) {u : Unit} {P L' w' : Nat},
    c ≤ 1 → x < 2 ^ L → D < 2 ^ (n + a) → walk L₀ f p c a D L x = .ok u P L' w' →
    ∃ i m, x + 2 ^ L * Y = (2 * m + 1) * 2 ^ i ∧ ReachN (w' + 2 ^ L' * Y + 2 ^ (n + P) - (x + 2 ^ L * Y))
      (BC (n + a) (2 ^ (n + a) - 1 - D) (gp p c i m)) (Z (n + P) (w' + 2 ^ L' * Y + 2 ^ (n + P)))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | f + 1, p, c, a, D, L, x, u, P, L', w', hc, hx, hD, h => by
    unfold walk at h
    have hle0 : 2 ^ (L₀ + a) ≤ 2 ^ (n + a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    split at h
    case isTrue hj =>
      obtain ⟨rfl, rfl, -⟩ := hj
      simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at h
      generalize low0 x / 2 = j at h
      generalize low0 (x ^^^ (x / 2 ^ (2 * j + 1))) / (4 * j + 2) = k at h
      generalize D * 2 ^ ((6 * j + 3) * k) + _ = E at h
      generalize x / 2 ^ ((4 * j + 2) * k) = y at h
      split at h
      case isFalse => cases h
      rename_i hcond
      obtain ⟨he, hE, hk1, hk, hy, hD1⟩ := hcond
      rw [pow_succ' (n + a)] at hle0
      obtain ⟨B, hB⟩ : ∃ B, 2 * 2 ^ (2 * j) = B + 1 + 1 := ⟨2 * 2 ^ (2 * j) - 2, by have := Nat.two_pow_pos (2 * j); omega⟩
      obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ (6 * j + 3) = Q + 1 + 1 := ⟨2 ^ (6 * j + 3) - 2, by
        have := Nat.two_pow_pos (6 * j); have : 2 ^ (6 * j + 3) = 2 ^ (6 * j) * 8 := Nat.pow_add ..; omega⟩
      rw [hB, Nat.add_sub_cancel] at he
      rw [hQ, Nat.add_sub_cancel] at hE
      have hDr : E = Dr j k D := by
        have := D_closed j (Q + 1) hQ k D
        rw [Nat.mul_comm (2 ^ _), ← hE] at this
        exact (Nat.eq_of_mul_eq_mul_right (show 0 < Q + 1 by omega) (Nat.add_right_cancel this)).symm
      subst hDr
      have eL : 2 ^ L = 2 ^ ((4 * j + 2) * k) * 2 ^ (L - (4 * j + 2) * k) := by rw [← Nat.pow_add]; congr 1; omega
      have eX : Xr j (y + 2 ^ (L - (4 * j + 2) * k) * Y) k = x + 2 ^ L * Y := by
        have := X_closed j (y + 2 ^ (L - (4 * j + 2) * k) * Y) (B + 1) hB k
        apply Nat.eq_of_mul_eq_mul_right (show 0 < B + 1 by omega)
        apply Nat.add_right_cancel (m := 2 ^ (2 * j))
        rw [this, eL]
        grind
      obtain ⟨j1, j2⟩ := many_pairs j (y + 2 ^ (L - (4 * j + 2) * k) * Y) k (n + a) D (by omega)
      have hb := Nat.two_pow_pos (2 * j + 1)
      obtain ⟨i', m', h3, h6⟩ := walk_ok L₀ n hn Y f _ _ _ _ _ _ (by omega) hy (by rw [← Nat.add_assoc]; omega) h
      have hle : y + 2 ^ (L - (4 * j + 2) * k) * Y ≤ x + 2 ^ L * Y := by
        have hp := Nat.two_pow_pos ((4 * j + 2) * k)
        have h1 : 2 ^ (L - (4 * j + 2) * k) * Y ≤ 2 ^ L * Y :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : (y * (B + 1) + 2 ^ (2 * j)) * 1 ≤ (y * (B + 1) + 2 ^ (2 * j)) * 2 ^ ((4 * j + 2) * k) := Nat.mul_le_mul_left _ hp
        have h3 : y ≤ x := Nat.le_of_mul_le_mul_right (show y * (B + 1) ≤ x * (B + 1) by omega) (by omega)
        omega
      rw [eX] at j1
      rw [← gp0_zero, ← h3, ← Nat.add_assoc] at h6
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Xr] at eX
      refine ⟨2 * j, _, eX.symm, ?_⟩
      rw [← gp0_zero, eX]
      exact (j1.trans' h6).mono (by omega)
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at h
    generalize low0 x = i at h
    split at h
    case isFalse => cases h
    rename_i hcond
    obtain ⟨hi, he, hD1⟩ := hcond
    have hm : x / 2 ^ (i + 1) < 2 ^ (L - (i + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show L - (i + 1) + (i + 1) = L by omega]
      exact hx
    refine ⟨i, x / 2 ^ (i + 1) + 2 ^ (L - (i + 1)) * Y, above Y hi he, ?_⟩
    rw [above Y hi he]
    generalize x / 2 ^ (i + 1) = m at *
    have big : m + 2 ^ (L - (i + 1)) * Y + 1 ≤ (2 * (m + 2 ^ (L - (i + 1)) * Y) + 1) * 2 ^ i :=
      Nat.le_trans (show _ ≤ 2 * (m + 2 ^ (L - (i + 1)) * Y) + 1 by omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i))
    have hle : 2 ^ (L₀ + a) ≤ 2 ^ (n + a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ' (n + a)] at hle
    have hD' : D + (2 ^ (i + 1) - 1 - c) < 2 ^ (n + a) := by omega
    have h1 := fill (n + a) D i (m + 2 ^ (L - (i + 1)) * Y) p c hc hD'
    generalize D + (2 ^ (i + 1) - 1 - c) = D at *
    have hlt : ∀ s, (2 * D + 1) * 2 ^ s < 2 ^ (n + a + 1 + s) := fun s => by
      have := le_push s hD'; have := Nat.two_pow_pos s; omega
    generalize (2 * (m + 2 ^ (L - (i + 1)) * Y) + 1) * 2 ^ i = X at *
    generalize hM : m + 2 ^ (L - (i + 1)) * Y = M at *
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
    · have ei : 2 * (i / 2) = i := by omega
      simp only [hi2, ite_true] at h
      cases p with
      | true =>
        simp only [ite_true] at h
        have hs := hlt (3 * (i / 2) + 1)
        obtain ⟨i', m', h3, h6⟩ := walk_ok L₀ n hn Y f _ _ _ _ _ _ (by omega) hm
          (by simp only [Nat.add_assoc] at hs ⊢; omega) h
        rw [hM] at h3 h6
        have h5 := r34 (i / 2) (Lw (n + a) (2 ^ (n + a) - 1 - D)) (rc M)
        rw [ei, ← Lw_pushz _ _ _ hD'] at h5
        rw [← gp0_zero, ← h3] at h6
        have := Nat.mul_pos (show 0 < 2 * D + 1 by omega) (Nat.two_pow_pos (3 * (i / 2) + 1))
        simp only [← Nat.add_assoc] at h5 h6 hs ⊢
        generalize (2 * D + 1) * 2 ^ (3 * (i / 2) + 1) = W at *
        rw [show 2 ^ (n + a + 1 + 3 * (i / 2) + 1) - W = 2 ^ (n + a + 1 + 3 * (i / 2) + 1) - 1 - (W - 1) by omega] at h5
        exact ((h1.trans' (reachN_of (n := 1) h5 (by omega))).trans' h6).mono (by omega)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨i', m', h3, h6⟩ := walk_ok L₀ n hn Y f _ _ _ _ _ _ (by omega) hm (by simpa only [Nat.add_assoc] using hlt _) h
        rw [hM] at h3 h6
        have h5 := r1 (i / 2) (Lw (n + a) (2 ^ (n + a) - 1 - D)) (rc M)
        rw [ei, ← Lw_push _ _ _ hD'] at h5
        rw [← gp1_one, ← h3] at h6
        simp only [← Nat.add_assoc] at h5 h6 ⊢
        exact ((h1.trans' (reachN_of (n := 1) h5 (by omega))).trans' h6).mono (by omega)
    · have ei : 2 * (i / 2) + 1 = i := by omega
      simp only [hi2, show ¬ (1 : Nat) = 0 by omega, ite_false] at h
      cases p with
      | true =>
        simp only [ite_true] at h
        split at h
        case isFalse => cases h
        rename_i hv
        cases h
        have h5 := r5 (i / 2) (Lw (n + a) (2 ^ (n + a) - 1 - D)) (rc M)
        rw [ei, ← Lw_push _ _ _ hD'] at h5
        have hs := hlt (3 * (i / 2) + 3)
        have h7 := toZ (n + a + 1 + (3 * (i / 2) + 3)) _ M
          (show 2 ^ (n + a + 1 + (3 * (i / 2) + 3)) - 1 - (2 * D + 1) * 2 ^ (3 * (i / 2) + 3) < _ by omega)
        have h8 := (h1.trans' (reachN_of (n := 0) h5 (by omega))).trans' h7
        simp only [← Nat.add_assoc] at h8 hs hv ⊢
        rw [show m - ((2 * D + 1) * 2 ^ (3 * (i / 2) + 3) + 1) + 2 ^ (L - (i + 1)) * Y + 2 ^ (n + a + 1 + 3 * (i / 2) + 3)
          = M + (2 ^ (n + a + 1 + 3 * (i / 2) + 3) - 1 - (2 * D + 1) * 2 ^ (3 * (i / 2) + 3)) by omega]
        exact h8.mono (by omega)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨i', m', h3, h6⟩ := walk_ok L₀ n hn Y f _ _ _ _ _ _ (by omega) hm (by simpa only [Nat.add_assoc] using hlt _) h
        rw [hM] at h3 h6
        have h5 := r2 (i / 2) (Lw (n + a) (2 ^ (n + a) - 1 - D)) (rc M)
        rw [ei, ← Lw_push _ _ _ hD'] at h5
        rw [← gp0_zero, ← h3] at h6
        simp only [← Nat.add_assoc] at h5 h6 ⊢
        exact ((h1.trans' (reachN_of (n := 1) h5 (by omega))).trans' h6).mono (by omega)

/-- `Z L₁ v₁`, the state after 16 rounds from the start of `RoundMapCheck.lean`, all of `v` in the window. -/
def queue0 : GapQueue.St Unit :=
  let s := (rounds 4 (1, 2)).getD (0, 0)
  ⟨(), s.1, s.2, s.1 + 1, [], []⟩

theorem queue0_reached : ReachN 0 init (Z queue0.n queue0.w) :=
  ((show ReachN 0 init (Z 1 2) from ⟨38, by decide, RoundMap.start⟩).trans'
    (rounds_spec 4 (s := (1, 2)) (s' := (queue0.n, queue0.w)) (by decide +kernel))).mono (Nat.zero_le _)

/-- The machine reaches `Z n N`, in at least about `N` steps. -/
def At (_ : Unit) (N n : Nat) : Prop := 2 ^ n ≤ N ∧ ReachN (N - queue0.w) init (Z n N)

theorem loc_sound : Sound loc At := by
  intro u L w u' P L' w' Y n h hw hL _ hP _ hat
  obtain ⟨_, h1⟩ := hat
  refine ⟨Nat.le_add_left _ _, ?_⟩
  unfold loc at h
  split at h
  case isFalse => cases h
  rename_i hw1
  obtain ⟨i, m, h3, h2⟩ := walk_ok L n hL Y 1000 false 1 0 0 L (w + 1) (by omega) hw1 (Nat.two_pow_pos _) h
  refine (h1.trans' (ReachN.trans' (m := 1) ?_ h2)).mono (by omega)
  refine reachN_of (t := 8 * n + 6 * i + 11) ?_ (by omega)
  have h5 := turn n i (z2 (rc m))
  rw [← rc_ones, ← h3, ← Lw_zero, ← Lw_full, ← Ew_one] at h5
  rw [show w + 1 + 2 ^ L * Y - 1 = w + 2 ^ L * Y by omega] at h5
  exact h5

/-- Rounds with `rnd` on the whole number, until the top digit is digit `n` again. -/
def whole : Nat → Nat → Nat → Option (GapQueue.St Unit)
  | 0, _, _ => none
  | f + 1, n, v => match rnd n v with
    | some (n, v) => if 2 ^ n ≤ v ∧ v < 2 ^ (n + 1) then some ⟨(), n, v, n + 1, [], []⟩ else whole f n v
    | none => none

theorem whole_sound : ∀ (f n v : Nat) (s : GapQueue.St Unit), ReachN (v - queue0.w) init (Z n v) → whole f n v = some s →
    s.Ok ∧ At s.fl s.N s.n
  | 0, _, _, _, _, h => by cases h
  | f + 1, n, v, s, h1, h => by
    unfold whole at h
    split at h
    · rename_i n' v' hr
      have h2 := (h1.trans' (rnd_spec hr)).mono (n := v' - queue0.w) (by omega)
      split at h
      · rename_i hv
        cases h
        have e : GapQueue.St.N (⟨(), n', v', n' + 1, [], []⟩ : GapQueue.St Unit) = v' := by simp [St.N, St.q, hi]
        exact ⟨⟨hv.2, rfl⟩, by rw [e]; exact hv.1, by rw [e]; exact h2⟩
      · exact whole_sound f n' v' s h2 h
    · cases h

/-- One round on the queue, or a few on the whole number. -/
def next (s : GapQueue.St Unit) : Option (GapQueue.St Unit) :=
  match step2 loc 64 1 s with
  | some s' => some s'
  | none =>
    let s := grow 40 (grow 40 s)
    if s.front.isEmpty && s.back.isEmpty then whole 100 s.n s.w else none

theorem next_sound {s s' : GapQueue.St Unit} (h1 : s.Ok) (h2 : At s.fl s.N s.n) (h : next s = some s') :
    s'.Ok ∧ At s'.fl s'.N s'.n := by
  unfold next at h
  split at h
  · rename_i s1 hs
    cases h
    exact step2_sound loc_sound 64 1 s _ h1 h2 hs
  · obtain ⟨a1, a2, a3, a4⟩ := grow_sound 40 s h1
    obtain ⟨b1, b2, b3, b4⟩ := grow_sound 40 _ a1
    simp only at h
    split at h
    · rename_i he
      rw [← a4, ← b4, ← a3, ← b3] at h2
      generalize grow 40 (grow 40 s) = s1 at *
      obtain ⟨fl, n, w, L, f, b⟩ := s1
      simp only [Bool.and_eq_true, List.isEmpty_iff] at he
      obtain ⟨rfl, rfl⟩ := he
      have e : GapQueue.St.N (⟨fl, n, w, L, [], []⟩ : GapQueue.St Unit) = w := by simp [St.N, St.q, hi]
      rw [e] at h2
      exact whole_sound 100 n w s' h2.2 h
    · cases h

/-- `k` times `next`. -/
def many : Nat → GapQueue.St Unit → Option (GapQueue.St Unit)
  | 0, s => some s
  | k + 1, s => match next s with
    | some s' => many k s'
    | none => none

theorem many_sound : ∀ (k : Nat) (s s' : GapQueue.St Unit), s.Ok → At s.fl s.N s.n → many k s = some s' →
    s'.Ok ∧ At s'.fl s'.N s'.n
  | 0, s, s', h1, h2, h => by cases h; exact ⟨h1, h2⟩
  | k + 1, s, s', h1, h2, h => by
    unfold many at h
    split at h
    · rename_i s1 hs
      obtain ⟨a, b⟩ := next_sound h1 h2 hs
      exact many_sound k s1 s' a b h
    · cases h

/-- `k` rounds lead to a state with top digit at `n + 1` or higher. -/
def far (k n : Nat) : Bool :=
  match many k queue0 with
  | some s => decide (n + 1 ≤ s.n)
  | none => false

theorem runs_of_far {k n : Nat} (hn : queue0.n + 1 ≤ n) (h : far k n = true) : ∃ c, steps (2 ^ n) init = some c := by
  unfold far at h
  split at h
  · next s hs =>
    have h := of_decide_eq_true h
    obtain ⟨_, hN, t, ht, hr⟩ := many_sound k queue0 s ⟨by decide +kernel, rfl⟩
      ⟨by decide +kernel, queue0_reached.mono (by rw [show queue0.N = queue0.w from rfl, Nat.sub_self]; exact Nat.le_refl 0)⟩ hs
    have h1 := Nat.pow_le_pow_right (n := 2) (by omega) h
    have h2 := Nat.pow_le_pow_right (n := 2) (by omega) hn
    have h3 : queue0.w < 2 ^ (queue0.n + 1) := by decide +kernel
    rw [pow_succ'] at h1
    rw [show t = 2 ^ n + (t - 2 ^ n) by omega] at hr
    exact steps_le trans hr
  · cases h

end RoundMap

end H152797
#print axioms H152797.RoundMap.runs_of_far
