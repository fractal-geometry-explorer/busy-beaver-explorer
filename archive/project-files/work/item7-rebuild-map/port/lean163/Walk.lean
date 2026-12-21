import Steps_start
import Steps_0001h7

/-!
# The rebuild is the closed map

After its first step (`Steps_start.lean`) a rebuild of this machine has one reading state: suffix `0001` with
header `0110111`, the unread digits X of the up-counter above it.  The counter on the tape is then N >> 1 plus 1
(N's lowest digit 1 was read, `inc`).  Each step (`Steps_0001h7.lean`) reads the pairs of X from the bottom: a run
of pairs `00`, then a pair (lower digit first): (1, 0) goes on (suffix `0000`, then a tick back to `0001`), (0, 1)
and (1, 1) end the rebuild.

`walk` is that reading as a function of the pairs of X: it counts the pairs read and collects the deficit of the
down-counter, e = 2^lv − V − 2 at each `0001` state, term by term; at the end the deficit is δ and the new
down-counter is 2^lv' − δ.  `rebuild_walk` proves that the machine follows it from every V = 0 moment whose walk
stops with its stop pair inside the counter and below the size bound 2 i + 2 ≤ n.  `py/map.py` gives the same j and
δ in its recursion on N (checked on random counters, `py/walk_check.py`).
-/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace H163594
open TM

local notation "rf" => List.replicate

/-! ## Pairs of digits -/

/-- The digits read in pairs, lowest first: (lower digit, upper digit). -/
def pairsOf : List Bool → List (Bool × Bool)
  | a :: b :: t => (a, b) :: pairsOf t
  | [a] => [(a, false)]
  | [] => []

theorem pairsOf_rf (b : Bool) (t : List Bool) : ∀ r : Nat, pairsOf (rf (2 * r) b ++ t) = rf r (b, b) ++ pairsOf t
  | 0 => rfl
  | r + 1 => by
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    show pairsOf (b :: b :: (rf (2 * r) b ++ t)) = _
    rw [pairsOf, pairsOf_rf b t r]
    rfl

/-! ## The walk -/

/-- The walk over the pairs: k pairs `00` skipped since the last term, p pairs read before them, e the deficit.
Returns (i, δ): i pairs read in all, δ the deficit of the new down-counter. -/
def walk : List (Bool × Bool) → Nat → Nat → Nat → Option (Nat × Nat)
  | [], _, _, _ => none
  | (false, false) :: rest, k, p, e => walk rest (k + 1) p e
  | (true, false) :: rest, k, p, e =>
    walk rest 0 (p + k + 1) (e * 2 ^ (5 * k + 5) + 2 ^ (5 * k + 3) * (2 ^ (2 * k + 3) - 1))
  | (false, true) :: _, k, p, e => some (p + k + 1, e * 2 ^ (5 * k + 7) + 2 ^ (5 * k + 5) * (2 ^ (2 * k + 4) - 1) + 1)
  | (true, true) :: _, k, p, e => some (p + k + 1, e * 2 ^ (5 * k + 7) + 2 ^ (5 * k + 5) * (2 ^ (2 * k + 3) - 1) + 4)

theorem walk_skip (rest : List (Bool × Bool)) (p e : Nat) :
    ∀ r k : Nat, walk (rf r (false, false) ++ rest) k p e = walk rest (k + r) p e
  | 0, k => rfl
  | r + 1, k => by
    rw [List.replicate_succ, List.cons_append]
    show walk (rf r (false, false) ++ rest) (k + 1) p e = _
    rw [walk_skip rest p e r (k + 1)]
    congr 1; omega

theorem walk_ge : ∀ (l : List (Bool × Bool)) (k p e i δ : Nat), walk l k p e = some (i, δ) → p + k + 1 ≤ i
  | [], _, _, _, _, _, h => by simp [walk] at h
  | (false, false) :: rest, k, p, e, i, δ, h => by
    have := walk_ge rest (k + 1) p e i δ h; omega
  | (true, false) :: rest, k, p, e, i, δ, h => by
    have := walk_ge rest 0 _ _ i δ h; omega
  | (false, true) :: _, k, p, e, i, δ, h => by simp [walk] at h; omega
  | (true, true) :: _, k, p, e, i, δ, h => by simp [walk] at h; omega

/-! ## The configurations -/

/-- The reading state: suffix `0001`, header `0110111`. -/
def C1 (X : List Bool) (Ltop : Tape) (v : List Bool) (R0 : Tape) : Config :=
  ⟨cons false (cons false (app [true, false, false, false] (encU X Ltop))), app hdr1 (encV v R0), .E⟩

/-- The end of a rebuild: a tick configuration with header `0110101`. -/
def CE (X : List Bool) (Ltop : Tape) (v : List Bool) (R0 : Tape) : Config :=
  ⟨cons false (cons false (app [] (encU X Ltop))), app hdr0 (encV v R0), .E⟩

theorem pow_two_pos (a : Nat) : 1 ≤ 2 ^ a := Nat.one_le_two_pow

/-! ## One step of the walk, with its arithmetic -/

/-- A pair (1, 0) after k = 0 pairs `00`: the walk goes on, and the tick brings the suffix back to `0001`. -/
theorem go0 (Y : List Bool) (Ltop : Tape) (v : List Bool) (R0 : Tape) (e : Nat)
    (hv : val v + e + 2 = 2 ^ v.length) :
    ∃ v', Reach (C1 ([true, false] ++ Y) Ltop v R0) (C1 Y Ltop v' R0) ∧ v'.length = v.length + 5 ∧
      val v' + (e * 2 ^ (5 * 0 + 5) + 2 ^ (5 * 0 + 3) * (2 ^ (2 * 0 + 3) - 1)) + 2 = 2 ^ v'.length := by
  obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_01 Y Ltop v R0
  have hV : 1 ≤ val ([true, true, true, false, false] ++ z) := by simp [val_append, val]
  obtain ⟨w, hwl, hwv, hT⟩ := tick_step hdr1 (Or.inr rfl) [false, false, false] (encU Y Ltop) _ R0 hV
  have h1 : val ([true, true, true, false, false] ++ z) = 7 + 32 * val z := by rw [val_append]; rfl
  have h2 : ([true, true, true, false, false] ++ z).length = z.length + 5 := by simp
  rw [h1] at hwv
  rw [h2, hzl] at hwl
  refine ⟨w, hR.trans hT, by omega, ?_⟩
  rw [hwl, show 2 ^ (v.length + 0 + 5) = 2 ^ v.length * 32 by rw [Nat.add_zero, Nat.pow_add]]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.reducePow, Nat.reduceSub, Nat.reduceMul]
  omega

theorem pow_mul4 (a : Nat) : 2 ^ (a + 2) = 2 ^ a * 4 := by rw [Nat.pow_add]
theorem pow_mul16 (a : Nat) : 2 ^ (a + 4) = 2 ^ a * 16 := by rw [Nat.pow_add]

theorem sub_one_mul (B A c : Nat) (hA : 1 ≤ A) : B * (A * c - 1) + B = c * (A * B) ∨ c = 0 := by
  rcases Nat.eq_zero_or_pos c with h | h
  · exact Or.inr h
  · left
    have h1 : A * c - 1 + 1 = A * c := by
      have : 1 ≤ A * c := Nat.le_trans hA (Nat.le_mul_of_pos_right A h)
      omega
    calc B * (A * c - 1) + B = B * (A * c - 1 + 1) := by simp only [Nat.mul_add, Nat.mul_one]
      _ = c * (A * B) := by rw [h1] <;> grind

/-- A pair (1, 0) after k = r + 1 pairs `00`: the walk goes on, then a tick. -/
theorem goz (r : Nat) (Y : List Bool) (Ltop : Tape) (v : List Bool) (R0 : Tape) (e : Nat)
    (hv : val v + e + 2 = 2 ^ v.length) (hg : 2 ^ (2 * r + 3) ≤ val v) :
    ∃ v', Reach (C1 (rf (2 * r + 2) false ++ [true, false] ++ Y) Ltop v R0) (C1 Y Ltop v' R0) ∧
      v'.length = v.length + (5 * (r + 1) + 5) ∧
      val v' + (e * 2 ^ (5 * (r + 1) + 5) + 2 ^ (5 * (r + 1) + 3) * (2 ^ (2 * (r + 1) + 3) - 1)) + 2 =
        2 ^ v'.length := by
  obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_01z r Y Ltop v R0 hg
  have hB : 2 ^ 1 ≤ 2 ^ (5 * r + 8) := Nat.pow_le_pow_right (by decide) (by omega)
  have hA := pow_two_pos (2 * r)
  have hV1 : val (rf (5 * r + 8) true ++ [false, false] ++ z) + 2 = 2 ^ (5 * r + 8) + 2 ^ (5 * r + 8) * 4 * val z + 1 := by
    rw [List.append_assoc, val_append, val_append, List.length_replicate,
      show val [false, false] = 0 from rfl, show ([false, false] : List Bool).length = 2 from rfl]
    have := val_replicate_true (5 * r + 8)
    rw [show 2 ^ 2 = 4 from rfl]; grind
  have hl1 : (rf (5 * r + 8) true ++ [false, false] ++ z).length = z.length + (5 * r + 10) := by simp; omega
  obtain ⟨w, hwl, hwv, hT⟩ := tick_step hdr1 (Or.inr rfl) [false, false, false] (encU Y Ltop) (rf (5 * r + 8) true ++ [false, false] ++ z) R0 (by omega)
  refine ⟨w, hR.trans hT, by rw [hwl, hl1, hzl]; omega, ?_⟩
  rw [hwl, hl1, show z.length = v.length by omega,
    show (2 : Nat) ^ (v.length + (5 * r + 10)) = 2 ^ v.length * (2 ^ (5 * r + 8) * 4) by
      rw [Nat.pow_add, show 5 * r + 10 = 5 * r + 8 + 2 by omega, pow_mul4],
    show (2 : Nat) ^ (5 * (r + 1) + 5) = 2 ^ (5 * r + 8) * 4 by
      rw [show 5 * (r + 1) + 5 = 5 * r + 8 + 2 by omega, pow_mul4],
    show 5 * (r + 1) + 3 = 5 * r + 8 by omega,
    show (2 : Nat) ^ (2 * (r + 1) + 3) = 2 ^ (2 * r) * 32 by
      rw [show 2 * (r + 1) + 3 = 2 * r + 5 by omega, Nat.pow_add]]
  generalize 2 ^ (2 * r) = A at *
  generalize 2 ^ (5 * r + 8) = B at *
  generalize 2 ^ v.length = T at *
  rcases sub_one_mul B A 32 hA with h1 | h1
  · generalize B * (A * 32 - 1) = X at *
    subst hv
    grind
  · omega

/-- A pair (0, 1) after no pair `00`: the rebuild ends. -/
theorem stop10 (Y : List Bool) (Ltop : Tape) (v : List Bool) (R0 : Tape) (e : Nat)
    (hv : val v + e + 2 = 2 ^ v.length) (hg : 2 ≤ val v) :
    ∃ z, Reach (C1 ([false, true] ++ Y) Ltop v R0) (CE Y Ltop z R0) ∧ z.length = v.length + (5 * 0 + 7) ∧
      val z + (e * 2 ^ (5 * 0 + 7) + 2 ^ (5 * 0 + 5) * (2 ^ (2 * 0 + 4) - 1) + 1) = 2 ^ z.length := by
  obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_10 Y Ltop v R0 hg
  refine ⟨_, hR, by simp; omega, ?_⟩
  have h1 : val ([true, true, true, true, true, false, false] ++ z) = 31 + 128 * val z := by rw [val_append]; rfl
  rw [h1, show ([true, true, true, true, true, false, false] ++ z).length = v.length + 7 by simp; omega]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd]
  rw [Nat.pow_add, ← hv]
  simp only [Nat.reducePow]
  omega

/-- A pair (1, 1) after no pair `00`: the rebuild ends. -/
theorem stop11 (Y : List Bool) (Ltop : Tape) (v : List Bool) (R0 : Tape) (e : Nat)
    (hv : val v + e + 2 = 2 ^ v.length) :
    ∃ z, Reach (C1 ([true, true] ++ Y) Ltop v R0) (CE Y Ltop z R0) ∧ z.length = v.length + (5 * 0 + 7) ∧
      val z + (e * 2 ^ (5 * 0 + 7) + 2 ^ (5 * 0 + 5) * (2 ^ (2 * 0 + 3) - 1) + 4) = 2 ^ z.length := by
  obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_11 Y Ltop v R0
  refine ⟨_, hR, by simp; omega, ?_⟩
  have h1 : val ([false, false, true, true, true, false, false] ++ z) = 28 + 128 * val z := by rw [val_append]; rfl
  rw [h1, show ([false, false, true, true, true, false, false] ++ z).length = v.length + 7 by simp; omega]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd]
  rw [Nat.pow_add, ← hv]
  simp only [Nat.reducePow]
  omega

/-- A pair (0, 1) after k = r + 1 pairs `00`: the rebuild ends. -/
theorem stop10z (r : Nat) (Y : List Bool) (Ltop : Tape) (v : List Bool) (R0 : Tape) (e : Nat)
    (hv : val v + e + 2 = 2 ^ v.length) (hg : 2 ^ (2 * r + 4) ≤ val v) :
    ∃ z, Reach (C1 (rf (2 * r + 3) false ++ [true] ++ Y) Ltop v R0) (CE Y Ltop z R0) ∧
      z.length = v.length + (5 * (r + 1) + 7) ∧
      val z + (e * 2 ^ (5 * (r + 1) + 7) + 2 ^ (5 * (r + 1) + 5) * (2 ^ (2 * (r + 1) + 4) - 1) + 1) =
        2 ^ z.length := by
  obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_10z r Y Ltop v R0 hg
  have hB := pow_two_pos (5 * r + 10)
  have hA := pow_two_pos (2 * r)
  have hV1 : val (rf (5 * r + 10) true ++ [false, false] ++ z) + 1 = 2 ^ (5 * r + 10) + 2 ^ (5 * r + 10) * 4 * val z := by
    rw [List.append_assoc, val_append, val_append, List.length_replicate,
      show val [false, false] = 0 from rfl, show ([false, false] : List Bool).length = 2 from rfl]
    have := val_replicate_true (5 * r + 10)
    rw [show 2 ^ 2 = 4 from rfl]; grind
  refine ⟨_, hR, by simp; omega, ?_⟩
  rw [show (rf (5 * r + 10) true ++ [false, false] ++ z).length = v.length + (5 * r + 10 + 2) by simp; omega,
    show (2 : Nat) ^ (v.length + (5 * r + 10 + 2)) = 2 ^ v.length * (2 ^ (5 * r + 10) * 4) by
      rw [Nat.pow_add, pow_mul4],
    show (2 : Nat) ^ (5 * (r + 1) + 7) = 2 ^ (5 * r + 10) * 4 by
      rw [show 5 * (r + 1) + 7 = 5 * r + 10 + 2 by omega, pow_mul4],
    show 5 * (r + 1) + 5 = 5 * r + 10 by omega,
    show (2 : Nat) ^ (2 * (r + 1) + 4) = 2 ^ (2 * r) * 64 by
      rw [show 2 * (r + 1) + 4 = 2 * r + 6 by omega, Nat.pow_add]]
  generalize 2 ^ (2 * r) = A at *
  generalize 2 ^ (5 * r + 10) = B at *
  generalize 2 ^ v.length = T at *
  rcases sub_one_mul B A 64 hA with h1 | h1
  · generalize B * (A * 64 - 1) = X at *
    subst hv
    grind
  · omega

/-- A pair (1, 1) after k = r + 1 pairs `00`: the rebuild ends. -/
theorem stop11z (r : Nat) (Y : List Bool) (Ltop : Tape) (v : List Bool) (R0 : Tape) (e : Nat)
    (hv : val v + e + 2 = 2 ^ v.length) (hg : 2 ^ (2 * r + 3) ≤ val v) :
    ∃ z, Reach (C1 (rf (2 * r + 2) false ++ [true, true] ++ Y) Ltop v R0) (CE Y Ltop z R0) ∧
      z.length = v.length + (5 * (r + 1) + 7) ∧
      val z + (e * 2 ^ (5 * (r + 1) + 7) + 2 ^ (5 * (r + 1) + 5) * (2 ^ (2 * (r + 1) + 3) - 1) + 4) =
        2 ^ z.length := by
  obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_11z r Y Ltop v R0 hg
  have hB := pow_two_pos (5 * r + 8)
  have hA := pow_two_pos (2 * r)
  have hV1 : val ([false, false] ++ rf (5 * r + 8) true ++ [false, false] ++ z) + 4 =
      4 * 2 ^ (5 * r + 8) + 2 ^ (5 * r + 8) * 16 * val z := by
    rw [List.append_assoc, List.append_assoc, val_append, val_append, val_append, List.length_replicate,
      show val [false, false] = 0 from rfl, show ([false, false] : List Bool).length = 2 from rfl]
    have := val_replicate_true (5 * r + 8)
    rw [show 2 ^ 2 = 4 from rfl]; grind
  refine ⟨_, hR, by simp; omega, ?_⟩
  rw [show ([false, false] ++ rf (5 * r + 8) true ++ [false, false] ++ z).length = v.length + (5 * r + 8 + 4) by
      simp; omega,
    show (2 : Nat) ^ (v.length + (5 * r + 8 + 4)) = 2 ^ v.length * (2 ^ (5 * r + 8) * 16) by
      rw [Nat.pow_add, pow_mul16],
    show (2 : Nat) ^ (5 * (r + 1) + 7) = 2 ^ (5 * r + 8) * 16 by
      rw [show 5 * (r + 1) + 7 = 5 * r + 8 + 4 by omega, pow_mul16],
    show (2 : Nat) ^ (5 * (r + 1) + 5) = 2 ^ (5 * r + 8) * 4 by
      rw [show 5 * (r + 1) + 5 = 5 * r + 8 + 2 by omega, pow_mul4],
    show (2 : Nat) ^ (2 * (r + 1) + 3) = 2 ^ (2 * r) * 32 by
      rw [show 2 * (r + 1) + 3 = 2 * r + 5 by omega, Nat.pow_add]]
  generalize 2 ^ (2 * r) = A at *
  generalize 2 ^ (5 * r + 8) = B at *
  generalize 2 ^ v.length = T at *
  rcases sub_one_mul (B * 4) A 32 hA with h1 | h1
  · generalize B * 4 * (A * 32 - 1) = X at *
    subst hv
    grind
  · omega

/-! ## The whole walk -/

theorem lead_split (b : Bool) : ∀ X : List Bool, ∃ t Xr, X = rf t b ++ Xr ∧ (Xr = [] ∨ ∃ Z, Xr = (!b) :: Z)
  | [] => ⟨0, [], rfl, Or.inl rfl⟩
  | x :: xs => by
    by_cases hx : x = b
    · obtain ⟨t, Xr, h1, h2⟩ := lead_split b xs
      exact ⟨t + 1, Xr, by rw [hx, h1, List.replicate_succ, List.cons_append], h2⟩
    · refine ⟨0, x :: xs, rfl, Or.inr ⟨xs, ?_⟩⟩
      cases x <;> cases b <;> simp_all

/-- The size bound carried along the walk: after a pair (1, 0) behind k pairs `00`. -/
theorem bound_go (k e Q lv : Nat) (hQ : 2 * k + 2 ≤ Q) (hb : e + 2 + 2 ^ (Q + 2) ≤ 2 ^ lv) :
    e * 2 ^ (5 * k + 5) + 2 ^ (5 * k + 3) * (2 ^ (2 * k + 3) - 1) + 2 + 2 ^ (Q - (2 * k + 2) + 2) ≤
      2 ^ (lv + (5 * k + 5)) := by
  have eS : 2 ^ (Q + 2) = 2 ^ (Q - (2 * k + 2) + 2) * 2 ^ (2 * k + 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have e1 : 2 ^ (5 * k + 5) = 2 ^ (5 * k + 3) * 4 := by rw [show 5 * k + 5 = 5 * k + 3 + 2 by omega, pow_mul4]
  have e2 : 2 ^ (2 * k + 3) = 2 ^ (2 * k + 2) * 2 := by rw [Nat.pow_succ]
  have e3 : 2 ^ (lv + (5 * k + 5)) = 2 ^ lv * (2 ^ (5 * k + 3) * 4) := by rw [Nat.pow_add, e1]
  have hS : 4 ≤ 2 ^ (Q - (2 * k + 2) + 2) := by
    rw [pow_mul4]; have := pow_two_pos (Q - (2 * k + 2)); omega
  have hP := pow_two_pos (5 * k + 3)
  have hG := pow_two_pos (2 * k + 2)
  rw [eS] at hb
  rw [e1, e2, e3]
  generalize 2 ^ (Q - (2 * k + 2) + 2) = S at *
  generalize 2 ^ (5 * k + 3) = P at *
  generalize 2 ^ (2 * k + 2) = G at *
  generalize 2 ^ lv = T at *
  have m1 : (e + 2 + S * G) * (P * 4) ≤ T * (P * 4) := Nat.mul_le_mul_right _ hb
  have m2 : P * (G * 2 - 1) ≤ 2 * (P * G) := by
    have : P * (G * 2 - 1) ≤ P * (G * 2) := Nat.mul_le_mul_left _ (by omega)
    grind
  have m3 : 1 ≤ P * G := Nat.le_trans (by decide) (Nat.mul_le_mul hP hG)
  have m4 : S ≤ S * (P * G) := Nat.le_mul_of_pos_right _ (by omega)
  have m5 : P * G ≤ P * G * S := Nat.le_mul_of_pos_right _ (by omega)
  have m6 : (e + 2 + S * G) * (P * 4) = e * (P * 4) + 8 * P + 4 * (P * G * S) := by grind
  have m7 : S * (P * G) = P * G * S := by grind
  omega

theorem pairs_go (k : Nat) (Y : List Bool) :
    pairsOf (rf (2 * k) false ++ true :: false :: Y) = rf k (false, false) ++ (true, false) :: pairsOf Y := by
  rw [pairsOf_rf]; rfl

theorem pairs_11 (k : Nat) (Y : List Bool) :
    pairsOf (rf (2 * k) false ++ true :: true :: Y) = rf k (false, false) ++ (true, true) :: pairsOf Y := by
  rw [pairsOf_rf]; rfl

theorem pairs_10 (k : Nat) (Y : List Bool) :
    pairsOf (rf (2 * k + 1) false ++ true :: Y) = rf k (false, false) ++ (false, true) :: pairsOf Y := by
  rw [List.replicate_succ', List.append_assoc, pairsOf_rf]; rfl

theorem pairs_end1 (k : Nat) : pairsOf (rf (2 * k) false ++ [true]) = rf k (false, false) ++ [(true, false)] := by
  rw [pairsOf_rf]; rfl

theorem pairs_end0 (k : Nat) : pairsOf (rf (2 * k + 1) false) = rf k (false, false) ++ [(false, false)] := by
  rw [List.replicate_succ', pairsOf_rf]; rfl

theorem walk_zeros (k p e : Nat) : walk (pairsOf (rf (2 * k) false)) 0 p e = none := by
  rw [← List.append_nil (rf (2 * k) false), pairsOf_rf, walk_skip]; rfl

/-- **The machine follows the walk.**  From the reading state with unread digits X and a down-counter v of
deficit e + 2, if the walk over the pairs of X stops after i − p more pairs with deficit δ, inside X and with room
in V (the size bound), the machine reaches the end of the rebuild: the digits above the pairs read, header
`0110101`, a down-counter of 5 (i − p) + 2 more digits and deficit δ. -/
theorem loop (Ltop R0 : Tape) : ∀ (n : Nat) (X v : List Bool) (p e i δ : Nat), X.length ≤ n →
    val v + e + 2 = 2 ^ v.length → walk (pairsOf X) 0 p e = some (i, δ) →
    e + 2 + 2 ^ (2 * (i - p)) ≤ 2 ^ v.length → 2 * (i - p) ≤ X.length →
    ∃ z, Reach (C1 X Ltop v R0) (CE (X.drop (2 * (i - p))) Ltop z R0) ∧ z.length = v.length + 5 * (i - p) + 2 ∧
      val z + δ = 2 ^ z.length := by
  intro n
  induction n with
  | zero =>
    intro X v p e i δ hX hv hw hb hl
    obtain rfl : X = [] := List.length_eq_zero_iff.mp (by omega)
    simp [pairsOf, walk] at hw
  | succ n ih =>
    intro X v p e i δ hX hv hw hb hl
    have hvv : 2 ^ (2 * (i - p)) ≤ val v := by omega
    obtain ⟨t, Xr, rfl, hXr⟩ := lead_split false X
    obtain ⟨k, rfl | rfl⟩ : ∃ k, t = 2 * k ∨ t = 2 * k + 1 := ⟨t / 2, by omega⟩
    · rcases hXr with rfl | ⟨Z, rfl⟩
      · rw [List.append_nil, walk_zeros] at hw; cases hw
      simp only [Bool.not_false] at *
      rcases Z with _ | ⟨y, Y⟩
      · rw [pairs_end1, walk_skip] at hw; simp [walk] at hw
      cases y
      · -- a pair (1, 0): the walk goes on
        rw [pairs_go, walk_skip, Nat.zero_add] at hw
        simp only [walk] at hw
        have hge := walk_ge _ _ _ _ _ _ hw
        have hlen : (rf (2 * k) false ++ true :: false :: Y).length = 2 * k + 2 + Y.length := by simp; omega
        obtain ⟨v', hR, hl', hv'⟩ : ∃ v', Reach (C1 (rf (2 * k) false ++ true :: false :: Y) Ltop v R0) (C1 Y Ltop v' R0) ∧
            v'.length = v.length + (5 * k + 5) ∧
            val v' + (e * 2 ^ (5 * k + 5) + 2 ^ (5 * k + 3) * (2 ^ (2 * k + 3) - 1)) + 2 = 2 ^ v'.length := by
          rcases k with _ | r
          · exact go0 Y Ltop v R0 e hv
          · have hg : 2 ^ (2 * r + 3) ≤ val v :=
              Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hvv
            have := goz r Y Ltop v R0 e hv hg
            rw [show rf (2 * r + 2) false ++ [true, false] ++ Y = rf (2 * (r + 1)) false ++ true :: false :: Y by
              rw [List.append_assoc]; rfl] at this
            exact this
        have hb' := bound_go k e (2 * (i - p) - 2) v.length (by omega)
          (by rw [show 2 * (i - p) - 2 + 2 = 2 * (i - p) by omega]; exact hb)
        obtain ⟨z, hz1, hz2, hz3⟩ := ih Y v' (p + k + 1) _ i δ (by simp at hX; omega) (by omega) hw
          (by rw [hl', show 2 * (i - (p + k + 1)) = 2 * (i - p) - 2 - (2 * k + 2) + 2 by omega]; omega) (by simp at hl; omega)
        refine ⟨z, hR.trans ?_, by omega, hz3⟩
        rw [show 2 * (i - p) = (rf (2 * k) false ++ [true, false]).length + 2 * (i - (p + k + 1)) by simp; omega,
          show rf (2 * k) false ++ true :: false :: Y = (rf (2 * k) false ++ [true, false]) ++ Y by simp,
          List.drop_length_add_append]
        exact hz1
      · -- a pair (1, 1): the end
        rw [pairs_11, walk_skip, Nat.zero_add] at hw
        simp only [walk, Option.some.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        rw [show p + k + 1 - p = k + 1 by omega]
        rw [show p + k + 1 - p = k + 1 by omega] at hvv
        rw [show 2 * (k + 1) = (rf (2 * k) false ++ [true, true]).length by simp; omega,
          show rf (2 * k) false ++ true :: true :: Y = (rf (2 * k) false ++ [true, true]) ++ Y by simp,
          List.drop_left]
        rcases k with _ | r
        · obtain ⟨z, h1, h2, h3⟩ := stop11 Y Ltop v R0 e hv
          exact ⟨z, h1, by omega, h3⟩
        · have hg : 2 ^ (2 * r + 3) ≤ val v := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hvv
          obtain ⟨z, h1, h2, h3⟩ := stop11z r Y Ltop v R0 e hv hg
          refine ⟨z, ?_, by omega, h3⟩
          rw [show rf (2 * (r + 1)) false ++ [true, true] ++ Y = rf (2 * r + 2) false ++ [true, true] ++ Y from rfl]
          exact h1
    · rcases hXr with rfl | ⟨Y, rfl⟩
      · rw [List.append_nil, pairs_end0, walk_skip] at hw; simp [walk] at hw
      simp only [Bool.not_false] at *
      -- a pair (0, 1): the end
      rw [pairs_10, walk_skip, Nat.zero_add] at hw
      simp only [walk, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rw [show p + k + 1 - p = k + 1 by omega]
      rw [show p + k + 1 - p = k + 1 by omega] at hvv
      rw [show 2 * (k + 1) = (rf (2 * k + 1) false ++ [true]).length by simp; omega,
        show rf (2 * k + 1) false ++ true :: Y = (rf (2 * k + 1) false ++ [true]) ++ Y by simp,
        List.drop_left]
      rcases k with _ | r
      · obtain ⟨z, h1, h2, h3⟩ := stop10 Y Ltop v R0 e hv (Nat.le_trans (by decide) hvv)
        exact ⟨z, h1, by omega, h3⟩
      · have hg : 2 ^ (2 * r + 4) ≤ val v := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hvv
        obtain ⟨z, h1, h2, h3⟩ := stop10z r Y Ltop v R0 e hv hg
        refine ⟨z, ?_, by omega, h3⟩
        rw [show rf (2 * (r + 1) + 1) false ++ [true] ++ Y = rf (2 * r + 3) false ++ [true] ++ Y from rfl]
        exact h1

end H163594
