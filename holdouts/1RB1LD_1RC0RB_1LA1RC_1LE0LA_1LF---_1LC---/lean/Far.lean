import Count
import TM.GapQueue

/-!
# A fast version of the closed map: `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---`

One rebuild reads 2 i + 1 low digits of the up-counter N, moves the rest down over them, subtracts a small number and
writes one new digit 1 at the top (`nextS` in `Orbit.lean`).  `loc` is that step on a window of low digits, computed
with numbers instead of digit lists; `loc_sound` proves that it agrees with `nextS` whatever stands above the window.
So `TM/GapQueue.lean` can run the map with a queue, in constant time per rebuild on average.

`far` ends such a run at an even N, where `even_lasts` (`Count.lean`) gives at least 2^m further steps.
-/

set_option linter.unusedVariables false

namespace H163594
open TM TM.GapQueue

/-- `walk` on the `l` lowest digits of the number `x`; `none` if they do not decide it. -/
def wk : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | l + 2, x, k, p, e =>
    if x % 2 = 0 then
      if x / 2 % 2 = 0 then wk l (x / 2 / 2) (k + 1) p e
      else some (p + k + 1, e * 2 ^ (5 * k + 7) + 2 ^ (5 * k + 5) * (2 ^ (2 * k + 4) - 1) + 1)
    else
      if x / 2 % 2 = 0 then
        wk l (x / 2 / 2) 0 (p + k + 1) (e * 2 ^ (5 * k + 5) + 2 ^ (5 * k + 3) * (2 ^ (2 * k + 3) - 1))
      else some (p + k + 1, e * 2 ^ (5 * k + 7) + 2 ^ (5 * k + 5) * (2 ^ (2 * k + 3) - 1) + 4)
  | _, _, _, _, _ => none

/-- One rebuild on the window. -/
def loc (_ : Unit) (L w : Nat) : Loc Unit :=
  if w % 2 = 0 then
    if 2 ≤ L ∧ 4 ≤ w / 2 then .ok () 3 (L - 1) (w / 2 - 4) else .no
  else if w / 2 + 1 < 2 ^ (L - 1) then
    match wk (L - 1) (w / 2 + 1) 0 0 0 with
    | some (i, δ) =>
      let x := w >>> (2 * i + 1)
      if 2 * i + 2 ≤ L ∧ δ ≤ x then .ok () (5 * i + 3) (L - (2 * i + 1)) (x - δ) else .no
    | none => .no
  else .no

theorem wk_sound (Y : List Bool) : ∀ (l x k p e : Nat) (r : Nat × Nat), wk l x k p e = some r →
    walk (pairsOf (bitsOf l x ++ Y)) k p e = some r
  | 0, x, k, p, e, r, h => by simp [wk] at h
  | 1, x, k, p, e, r, h => by simp [wk] at h
  | l + 2, x, k, p, e, r, h => by
    rw [wk] at h
    simp only [bitsOf, List.cons_append, pairsOf]
    split at h
    · rename_i h1
      split at h
      · rename_i h2
        simp only [h1, h2]; exact wk_sound Y l _ _ _ _ r h
      · rename_i h2
        have h2' : x / 2 % 2 = 1 := by omega
        simp only [h1, h2']; exact h
    · rename_i h1
      have h1' : x % 2 = 1 := by omega
      split at h
      · rename_i h2
        simp only [h1', h2]; exact wk_sound Y l _ _ _ _ r h
      · rename_i h2
        have h2' : x / 2 % 2 = 1 := by omega
        simp only [h1', h2']; exact h

theorem bitsOf_split : ∀ (l m x Z : Nat), x < 2 ^ l → bitsOf (l + m) (x + 2 ^ l * Z) = bitsOf l x ++ bitsOf m Z
  | 0, m, x, Z, h => by obtain rfl : x = 0 := by simpa using h
                        simp [bitsOf]
  | l + 1, m, x, Z, h => by
    rw [Nat.pow_succ] at h
    have e : 2 ^ (l + 1) * Z = 2 * (2 ^ l * Z) := by rw [Nat.pow_succ]; grind
    have ih := bitsOf_split l m (x / 2) Z (by omega)
    rw [show l + 1 + m = (l + m) + 1 by omega, e]
    simp only [bitsOf, List.cons_append]
    rw [show (x + 2 * (2 ^ l * Z)) / 2 = x / 2 + 2 ^ l * Z by omega, ih,
      show (x + 2 * (2 ^ l * Z)) % 2 = x % 2 by omega]

theorem inc_append : ∀ (u z : List Bool), false ∈ u → inc (u ++ z) = inc u ++ z
  | [], z, h => by simp at h
  | false :: u, z, _ => rfl
  | true :: u, z, h => by simp only [List.cons_append, inc]; rw [inc_append u z (by simpa using h)]

theorem inc_bitsOf (m x : Nat) (h : x + 1 < 2 ^ m) : inc (bitsOf m x) = bitsOf m (x + 1) := by
  have hv : val (bitsOf m x) = x := val_bitsOf m x (by omega)
  have hl := length_bitsOf m x
  have h1 := val_inc (bitsOf m x) (mem_false_of_lt _ (by rw [hv, hl]; omega))
  rw [hv] at h1
  have h2 := length_inc (bitsOf m x)
  rw [← bitsOf_val (inc (bitsOf m x)), h1, h2, hl]

theorem drop_bitsOf : ∀ (k m x : Nat), (bitsOf (k + m) x).drop k = bitsOf m (x / 2 ^ k)
  | 0, m, x => by simp
  | k + 1, m, x => by
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [bitsOf, List.drop_succ_cons]
    rw [drop_bitsOf k m (x / 2), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]

/-- The machine gets from the V = 0 moment of s0 to that of the state (N, n). -/
def At (_ : Unit) (N n : Nat) : Prop := 1 ≤ n ∧ Reach (mc s0) (mc (bitsOf (n + 1) N, n))

/-- A shift of a number whose window has `L` digits. -/
theorem shift_split {w L Z j : Nat} (hj : j ≤ L) : (w + 2 ^ L * Z) / 2 ^ j = w / 2 ^ j + 2 ^ (L - j) * Z := by
  have e : 2 ^ L * Z = 2 ^ j * (2 ^ (L - j) * Z) := by rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]

theorem sub_shift (a b c d : Nat) (h : d ≤ a) : a - d + b + c = a + b + c - d := by omega

/-- One rebuild whose walk gives (i, δ), in terms of the window. -/
theorem at_next {L w Z n i δ : Nat} (hw : w < 2 ^ L) (hL : L ≤ n + 1) (hZ : Z < 2 ^ (n + 1 - L))
    (hr : rbW (bitsOf (n + 1) (w + 2 ^ L * Z)) = some (i, δ)) (hi : 2 * i + 2 ≤ L) (hδ : δ ≤ w / 2 ^ (2 * i + 1))
    (h : At () (w + 2 ^ L * Z) n) :
    At () (w / 2 ^ (2 * i + 1) - δ + 2 ^ (L - (2 * i + 1)) * Z + 2 ^ (n + (5 * i + 3))) (n + (5 * i + 3)) := by
  obtain ⟨h1, h2⟩ := h
  have hN : w + 2 ^ L * Z < 2 ^ (n + 1) := by
    have : 2 ^ (n + 1) = 2 ^ L * 2 ^ (n + 1 - L) := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ L * (Z + 1) ≤ 2 ^ L * 2 ^ (n + 1 - L) := Nat.mul_le_mul_left _ hZ
    rw [Nat.mul_add] at h3; omega
  have hn : nextS (bitsOf (n + 1) (w + 2 ^ L * Z), n) = some (bitsOf (n + 5 * i + 4)
      (val ((bitsOf (n + 1) (w + 2 ^ L * Z)).drop (2 * i + 1)) + 2 ^ (n + 5 * i + 3) - δ), n + 5 * i + 3) := by
    simp only [nextS, hr, length_bitsOf]
    rw [ite_eq_left (by omega)]
  rw [show n + 1 = (2 * i + 1) + (n - 2 * i) by omega, drop_bitsOf, val_bitsOf _ _ (by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    rwa [show n - 2 * i + (2 * i + 1) = n + 1 by omega]), shift_split (by omega)] at hn
  obtain ⟨-, t, -, ht⟩ := nextS_plus _ _ ⟨h1, by simp [length_bitsOf]; omega⟩ hn
  refine ⟨by omega, h2.trans ⟨t, ?_⟩⟩
  rw [show n + 1 = (2 * i + 1) + (n - 2 * i) by omega, ht]
  rw [show n + (5 * i + 3) + 1 = n + 5 * i + 4 by omega, show n + (5 * i + 3) = n + 5 * i + 3 by omega]
  rw [sub_shift _ _ _ _ hδ]

theorem loc_sound : Sound loc At := by
  intro fl L w fl' p L' w' Z n h hw hL hZ hp hL' hat
  cases L with
  | zero => simp [loc] at h
  | succ l =>
  have e2 : w + 2 ^ (l + 1) * Z = w + 2 * (2 ^ l * Z) := by rw [Nat.pow_succ]; grind
  unfold loc at h
  split at h
  · rename_i h0
    split at h
    · rename_i h1
      simp only [Loc.ok.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := h
      have := @at_next (l + 1) w Z n 0 4 hw hL hZ (by
        simp only [bitsOf]
        rw [show (w + 2 ^ (l + 1) * Z) % 2 = 0 by omega]; rfl) (by omega) (by simpa using h1.2) hat
      simpa using this
    · cases h
  · rename_i h0
    split at h
    · rename_i h1
      simp only [Nat.add_sub_cancel] at h h1
      split at h
      · rename_i i δ hwk
        split at h
        · rename_i h2
          simp only [Loc.ok.injEq] at h
          obtain ⟨-, rfl, rfl, rfl⟩ := h
          rw [Nat.shiftRight_eq_div_pow] at h2 ⊢
          refine at_next hw hL hZ ?_ h2.1 h2.2 hat
          simp only [bitsOf]
          rw [show (w + 2 ^ (l + 1) * Z) % 2 = 1 by omega, show (w + 2 ^ (l + 1) * Z) / 2 = w / 2 + 2 ^ l * Z by omega]
          show walk (pairsOf (inc (bitsOf n (w / 2 + 2 ^ l * Z) ++ [false]))) 0 0 0 = _
          have e : bitsOf n (w / 2 + 2 ^ l * Z) ++ [false] = bitsOf l (w / 2) ++ (bitsOf (n - l) Z ++ [false]) := by
            have := bitsOf_split l (n - l) (w / 2) Z (by omega)
            rw [show l + (n - l) = n by omega] at this
            rw [this, List.append_assoc]
          have hinc : inc (bitsOf l (w / 2) ++ (bitsOf (n - l) Z ++ [false]))
              = bitsOf l (w / 2 + 1) ++ (bitsOf (n - l) Z ++ [false]) := by
            rw [← inc_bitsOf l (w / 2) h1]
            exact inc_append _ _ (mem_false_of_lt _ (by rw [val_bitsOf _ _ (by omega), length_bitsOf]; omega))
          rw [e, hinc]
          exact wk_sound _ _ _ _ _ _ _ hwk
        · cases h
      · cases h
    · cases h

/-! ## A run from s0 -/

/-- The state s0, all of N in the window. -/
def start : GapQueue.St Unit := ⟨(), 28, 268311340, 29, [], []⟩

/-- N is even. -/
def even (s : GapQueue.St Unit) : Bool := 1 ≤ s.L && s.w % 2 == 0

/-- `k` rebuilds from s0, then on to an even N; the answer says whether n is at least `n` there. -/
def far (k n : Nat) : Bool :=
  match run loc 1000 k start with
  | some s => match seek loc 1000 even 1000 s with
    | some s => decide (n ≤ s.n)
    | none => false
  | none => false

theorem start_at : start.Ok ∧ At start.fl start.N start.n := by
  refine ⟨⟨by decide, rfl⟩, by decide, 0, rfl⟩

theorem far_sound {k n : Nat} (h : far k n = true) : Lasts (2 ^ n) (mc s0) := by
  unfold far at h
  split at h
  · rename_i s1 h1
    split at h
    · rename_i s2 h2
      have hn := of_decide_eq_true h
      obtain ⟨a1, a2⟩ := run_sound loc_sound 1000 k start s1 start_at.1 start_at.2 h1
      obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩ := seek_sound loc_sound 1000 even 1000 s1 s2 a1 a2 h2
      simp only [even, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at b5
      refine Lasts.after b4 ?_
      obtain ⟨t, ht, c, hc⟩ := even_lasts s2.n (bitsOf s2.n (s2.N / 2)) b3 (by simp [length_bitsOf])
      refine ⟨t, Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) ht, c, ?_⟩
      have e : s2.N % 2 = 0 := by
        obtain ⟨l, hl⟩ : ∃ l, s2.L = l + 1 := ⟨s2.L - 1, by omega⟩
        unfold St.N
        rw [hl, Nat.pow_succ, Nat.mul_comm (2 ^ l) 2, Nat.mul_assoc]; omega
      have e' : bitsOf (s2.n + 1) s2.N = false :: bitsOf s2.n (s2.N / 2) := by simp only [bitsOf, e]; rfl
      simp only [mc, e']
      exact hc
    · cases h
  · cases h

/-- The run from blank tape lasts at least 2^n steps if `far k n` holds. -/
theorem lasts_of_far {k n : Nat} (h : far k n = true) : Lasts (2 ^ n) init :=
  Lasts.after blank_to_s0 (far_sound h)

theorem runs_of_far {k n : Nat} (h : far k n = true) : ∃ c, steps (2 ^ n) init = some c := by
  obtain ⟨t, ht, c, hc⟩ := lasts_of_far h
  rw [show t = 2 ^ n + (t - 2 ^ n) by omega] at hc
  exact steps_le trans hc

end H163594
