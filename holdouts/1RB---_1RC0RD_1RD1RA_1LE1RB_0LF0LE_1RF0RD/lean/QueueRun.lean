import LongRun
import TM.BlockQueue

/-!
# 1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD: the round map, run with a queue

A round takes `(d, M, Y)` with `Y < 2^(d+1)`, `d < M`, to the next such triple (`ov`, `LongRun.lean`).  In terms of
`D = 2^(d+1) - Y` and `e = M - (d+1)` it is a queue: `D` even becomes `D - 1`, and for `D` odd a few low digits of
`D + 1` are eaten and a small number is subtracted from the rest; then a digit 1 is written at position `M` (less the
number of digits eaten), with `e` zeros below it.  So the digits in between are never looked at.

`loc` is one round on a window of low digits of `D`; `loc_sound` proves that it agrees with `ov` whatever stands above
the window.  `TM/BlockQueue.lean` then runs the map in nearly constant time per round.
-/

namespace H140108

open TM BlockQueue

/-! ## The round on a window -/

/-- `kgo` on a window `x` of `L` digits: `dw` more bits in the string than at the start, `c` digits eaten.  Every pass
reads `0^z 1`; the number `z` comes from `log2` and is checked. -/
def kw : Nat → Nat → Nat → Nat → Nat → Nat → Loc Nat
  | 0, _, _, _, _, _ => .no
  | n + 1, dw, v, c, L, x =>
    let z := Nat.log2 (x ^^^ (x - 1))
    let o := x >>> (z + 1)
    if (2 * o + 1) <<< z = x ∧ z + 1 ≤ L then
      let a := 1 + 2 * (v + 2 * (2 ^ z - 1))
      if z % 2 = 0 then
        let b := 2 ^ (3 * (z / 2)) * a
        if b ≤ 2 * o then .ok (dw + 3 * (z / 2) + c + z) 0 (L - z) (2 * o - b) else .no
      else kw n (dw + 3 * (z / 2) + 3) (1 + 2 ^ (3 * (z / 2) + 2) * a) (c + z + 1) (L - (z + 1)) o
    else .no

/-- One round on the window; the flag is `e = M - (d+1)`. -/
def loc (e L w : Nat) : Loc Nat :=
  if w % 2 = 0 then if 1 ≤ L ∧ 1 ≤ w then .ok 0 e L (w - 1) else .no
  else match kw (L + 1) 0 0 0 L (w + 1) with
    | .ok e' _ L' x => .ok e' e L' x
    | .no => .no

/-! ## Soundness -/

theorem kgo_zeros (w m h : Nat) (hm : 1 ≤ m) : ∀ (z f v l : Nat),
    kgo (f + z) w v l (m + z) (2 ^ z * h) = kgo f w (v + 2 * 2 ^ l * (2 ^ z - 1)) (l + z) m h
  | 0, f, v, l => by simp
  | z + 1, f, v, l => by
    have h1 : 2 ^ (z + 1) * h = 2 * (2 ^ z * h) := by rw [pow_succ', Nat.mul_assoc]
    have h2 : (m + (z + 1) == 1) = false := by simp; omega
    have hp := two_pow_pos z
    rw [← Nat.add_assoc f, kgo, h1, show 2 * (2 ^ z * h) % 2 = 0 by omega, h2]
    simp only [BEq.rfl, Bool.cond_true, Bool.cond_false]
    rw [show m + (z + 1) - 1 = m + z by omega, show 2 * (2 ^ z * h) / 2 = 2 ^ z * h by omega, kgo_zeros w m h hm z,
      show l + 1 + z = l + (z + 1) by omega]
    congr 1
    obtain ⟨a, ha⟩ : ∃ a, 2 ^ z = a + 1 := ⟨2 ^ z - 1, by omega⟩
    rw [pow_succ' l, pow_succ' z, ha, show 2 * (a + 1) - 1 = 1 + 2 * a by omega, Nat.add_sub_cancel, Nat.mul_add,
      Nat.mul_one, Nat.add_assoc]
    congr 2
    ac_rfl

/-- A block `0^z` read by `kgo`, up to the digit 1 behind it. -/
theorem kgo_block (f w v z m O : Nat) (hf : z + m ≤ f) (hm : 2 ≤ m) :
    ∃ f', m ≤ f' + 1 ∧ kgo f w v 0 (m + z) (2 ^ z * (2 * O + 1)) =
      bif z % 2 == 0 then
        some (m - 2, w + 3 * (z / 2) + 2, 2 ^ (3 * (z / 2)) * (1 + 2 * (v + 2 * (2 ^ z - 1))) + 2 * (2 ^ (m - 2) - O))
      else kgo f' (w + 3 * (z / 2) + 3) (1 + 2 ^ (3 * (z / 2) + 2) * (1 + 2 * (v + 2 * (2 ^ z - 1)))) 0 (m - 1) O := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 + z := ⟨f - z - 1, by omega⟩
  refine ⟨f', by omega, ?_⟩
  rw [kgo_zeros w m _ (by omega) z, kgo, show (2 * O + 1) % 2 = 1 by omega, show (2 * O + 1) / 2 = O by omega]
  simp

theorem kw_ok : ∀ (n dw v c L x e' g' L' x' : Nat), kw n dw v c L x = .ok e' g' L' x' →
    ∀ W m Z f, m ≤ f → L + 2 ≤ m → x + 2 ^ L * Z < 2 ^ (m - 1) →
    ∃ t M' Y', L' + t = L ∧ kgo f (W + dw) v 0 m (x + 2 ^ L * Z) = some (m - t - 2, M', Y') ∧
      M' + c + t = W + e' + 2 ∧ Y' + (x' + 2 ^ L' * Z) = 2 ^ (m - t - 1)
  | 0, _, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, dw, v, c, L, x, e', g', L', x', h => by
    intro W m Z f hf hL hx
    unfold kw at h
    simp only at h
    generalize Nat.log2 (x ^^^ (x - 1)) = z at h
    generalize x >>> (z + 1) = o at h
    split at h
    · rename_i hz
      obtain ⟨h1, h2⟩ := hz
      rw [Nat.shiftLeft_eq, Nat.mul_comm] at h1
      obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 + z := ⟨L - (z + 1), by omega⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 + z := ⟨m - z - 2, by omega⟩
      have hj : 2 ^ (j + 1) * Z = 2 * (2 ^ j * Z) := by rw [pow_succ', Nat.mul_assoc]
      have key : x + 2 ^ (j + 1 + z) * Z = 2 ^ z * (2 * (o + 2 ^ j * Z) + 1) := by
        rw [← h1, Nat.pow_add, Nat.mul_right_comm, hj]; grind
      have hO : o + 2 ^ j * Z < 2 ^ k := by
        rw [key, show k + 2 + z - 1 = z + (k + 1) by omega, Nat.pow_add, pow_succ'] at hx
        have := Nat.lt_of_mul_lt_mul_left hx
        omega
      obtain ⟨f', hf', e⟩ := kgo_block f (W + dw) v z (k + 2) (o + 2 ^ j * Z) (by omega) (by omega)
      rw [key, e]
      split at h
      · rename_i hz2
        split at h
        · rename_i hb
          simp only [Loc.ok.injEq] at h
          obtain ⟨rfl, -, rfl, rfl⟩ := h
          refine ⟨z, W + dw + 3 * (z / 2) + 2,
            2 ^ (3 * (z / 2)) * (1 + 2 * (v + 2 * (2 ^ z - 1))) + 2 * (2 ^ k - (o + 2 ^ j * Z)),
            by omega, ?_, ?_, ?_⟩
          · rw [hz2]; simp only [BEq.rfl, Bool.cond_true]
            rw [show k + 2 + z - z - 2 = k by omega, Nat.add_sub_cancel]
          · omega
          · rw [show k + 2 + z - z - 1 = k + 1 by omega,
              show j + 1 + z - z = j + 1 by omega, hj, pow_succ' k]
            omega
        · cases h
      · rename_i hz2
        rw [show z % 2 = 1 by omega]
        simp only [show ((1 : Nat) == 0) = false from rfl, Bool.cond_false]
        obtain ⟨t, M', Y', e1, e2, e3, e4⟩ := kw_ok n _ _ _ _ _ _ _ _ _ h W (k + 2 - 1) Z f' (by omega) (by omega)
          (by rw [show j + 1 + z - (z + 1) = j by omega, show k + 2 - 1 - 1 = k by omega]; exact hO)
        rw [show j + 1 + z - (z + 1) = j by omega] at e1 e2
        refine ⟨t + z + 1, M', Y', by omega, ?_, by omega, ?_⟩
        · rw [show k + 2 + z - (t + z + 1) - 2 = k + 2 - 1 - t - 2 by omega, ← e2]; congr 1; omega
        · rw [e4]; congr 1; omega
    · cases h

/-- The machine reaches the configuration of the state `(e, D, d)`. -/
def At (e D d : Nat) : Prop :=
  ∃ Y t, Y + D = 2 ^ (d + 1) ∧ Nice d (d + 1 + e) Y ∧ steps t init = some (PN d (d + 1 + e) Y)

theorem at_next {e D d d' M' Y' e' D' : Nat} (h : At e D d) (hM : M' = d' + 1 + e') (hY : Y' + D' = 2 ^ (d' + 1))
    (hD : 1 ≤ D') (ho : ov d (d + 1 + e) (2 ^ (d + 1) - D) = some (d', M', Y')) : At e' D' d' := by
  obtain ⟨Y, t, h1, h2, h3⟩ := h
  subst hM
  rw [show 2 ^ (d + 1) - D = Y by omega] at ho
  obtain ⟨d1, M1, Y1, e1, hg, u, hu⟩ := round_spec h2
  rw [ho] at e1
  simp only [Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl, rfl⟩ := e1
  exact ⟨Y', t + u, hY, ⟨hg.1, by omega, hg.2.2⟩, TM.steps_seq trans h3 hu⟩

theorem loc_sound : Sound loc At := by
  intro e L w e' g L' w' Z n h hw hL hZ _ hat
  obtain ⟨Y, t, h1, h2, -⟩ := id hat
  obtain ⟨h2, -, -⟩ := h2
  obtain ⟨M, hM⟩ : ∃ M, M = n + 1 + e := ⟨_, rfl⟩
  have hp : 2 ^ (n + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
  have hps := pow_succ' M
  have hpw : 1 ≤ L → 2 ^ L * Z = 2 * (2 ^ (L - 1) * Z) := by
    intro h
    rw [← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel h]
  have hw1 : 1 ≤ L ∨ w = 0 := by
    cases L with
    | zero => simp at hw; exact Or.inr hw
    | succ L => exact Or.inl (by omega)
  have hR : 2 ^ (n + 1) - (w + 2 ^ L * Z) + 2 ^ M - 2 ^ (n + 1) = 2 ^ M - (w + 2 ^ L * Z) := by omega
  have hM2 : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  unfold loc at h
  split at h
  · rename_i h0
    split at h
    · rename_i hc
      simp only [Loc.ok.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have := hpw hc.1
      rw [Nat.sub_self, Nat.sub_zero, ← hM]
      refine at_next hat (M' := M + 1) (Y' := 2 ^ M - (w + 2 ^ L * Z) + 1) rfl (by omega) (by omega) ?_
      unfold ov ovR
      rw [← hM, hR, show (2 ^ M - (w + 2 ^ L * Z)) % 2 = 0 by omega]
      rfl
    · cases h
  · rename_i h0
    split at h
    · rename_i e1 g1 L1 x1 hk
      simp only [Loc.ok.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have hw2 := hpw (hw1.resolve_right (by omega))
      have e2 : 2 ^ L * (Z + 2 ^ (M - L)) = 2 ^ L * Z + 2 ^ M := by
        rw [Nat.mul_add, ← Nat.pow_add]; congr 2; omega
      obtain ⟨t, M', Y', e3, e4, e5, e6⟩ := kw_ok _ _ _ _ _ _ _ _ _ _ hk (M - 1) (M + 2) (Z + 2 ^ (M - L)) (M + 2)
        (Nat.le_refl _) (by omega) (by rw [e2, show M + 2 - 1 = M + 1 by omega]; omega)
      have e7 : 2 ^ L1 * (Z + 2 ^ (M - L)) = 2 ^ L1 * Z + 2 ^ (M - t) := by
        rw [Nat.mul_add, ← Nat.pow_add]; congr 2; omega
      rw [e7, show M + 2 - t - 1 = M - t + 1 by omega] at e6
      have hpt := two_pow_pos (M - t)
      rw [← hM, show M - (L - L1) = M - t by omega]
      refine at_next hat (M' := M') (Y' := Y') (by omega) (by omega) (by omega) ?_
      unfold ov ovR
      rw [← hM, hR, show (2 ^ M - (w + 2 ^ L * Z)) % 2 = 1 by omega,
        show 2 ^ (M + 1) + 1 - (2 ^ M - (w + 2 ^ L * Z)) = w + 1 + 2 ^ L * (Z + 2 ^ (M - L)) by rw [e2]; omega]
      simp only [show ((1 : Nat) == 0) = false from rfl, Bool.cond_false]
      rw [show M - t = M + 2 - t - 2 by omega]
      exact e4
    · cases h

/-! ## Long runs -/

/-- Phase 66 of the orbit, all of `D` in the window. -/
def start : BlockQueue.St Nat := ⟨0, 45, 2 ^ 46 - 35183822576035, 46, .nil, []⟩

theorem start_at : start.Ok ∧ At start.fl start.N start.n := by
  have h : orbit 66 = some (45, 46, 35183822576035) := by decide +kernel
  obtain ⟨t, -, ht⟩ := orbit_reach 66 _ _ _ h
  exact ⟨⟨by decide, trivial, by simp [start, St.q, Q.app, Q.len]⟩, 35183822576035, t,
    by simp [start, St.N, St.q, Q.app, Q.val], by unfold Nice; decide, ht⟩

/-- `d` is at least `n`, and the string is longer than the counter. -/
def big (n : Nat) (s : BlockQueue.St Nat) : Bool := decide (1 ≤ s.fl ∧ n ≤ s.n)

/-- Is the state `big` after `k` rounds from there, or after one more? -/
def far (k n : Nat) : Bool :=
  match BlockQueue.run loc k start with
  | some s => if big n s then true else (BlockQueue.run loc 1 s).any (big n)
  | none => false

theorem runs_of_far {k n : Nat} (h : far k n = true) : ∃ s c, 2 ^ n ≤ s ∧ steps s init = some c := by
  have main : ∀ s : BlockQueue.St Nat, At s.fl s.N s.n → big n s = true →
      ∃ s c, 2 ^ n ≤ s ∧ steps s init = some c := by
    intro s ha hb
    obtain ⟨Y, t, -, hn, ht⟩ := ha
    obtain ⟨h1, h2⟩ := of_decide_eq_true hb
    obtain ⟨u, c, hu, hc⟩ := long_of_nice hn (by omega) ⟨t, ht⟩
    exact ⟨u, c, Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hu, hc⟩
  unfold far at h
  split at h
  · rename_i s hs
    obtain ⟨h1, h2⟩ := run_sound loc_sound k start s start_at.1 start_at.2 hs
    split at h
    · rename_i hb; exact main s h2 hb
    · cases hs1 : BlockQueue.run loc 1 s with
      | none => rw [hs1] at h; cases h
      | some s1 => rw [hs1] at h; exact main s1 (run_sound loc_sound 1 s s1 h1 h2 hs1).2 h
  · cases h

/-- 1,000 rounds by the kernel, as a test of the queue. -/
theorem far_test : far 1000 4000 = true := by decide +kernel

end H140108

#print axioms H140108.runs_of_far
