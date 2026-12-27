import Epoch
import TM.FairShare

/-!
# How an epoch ends: a halt for the share `1/3 + (-1/2)^m / 6` of all starts

In an epoch `X(n, m)` pays 1 of the countdown `m` when `n % 4 = 0` and 2 otherwise (`game`, Epoch.lean).  With `n = 2 z + 4` the number follows
`2 k ↦ 3 k + 3`, `2 k + 1 ↦ 3 k + 5`.  At the end the machine halts or starts a new epoch from `X(4, m')`.  The parities of `z` are exact
coin flips over any `2^j` values in a row (`TM.FairShare`), so the number of halting starts is known exactly (`share`), and both endings
occur for every `m` (`both_ends`).  The run from blank tape starts every epoch with `n = 4`, that is `z = 0`.
-/

namespace H24009.Share

open TM FairShare

/-- `X(2 z + 4, m)`. -/
def X (m z : Nat) : Config := enc (E (2 * z + 4, m))

def W : Walk where
  q := 2
  p := 3
  A := fun _ r => 2 * r + 3
  out := fun m r => match m, r with
    | 0, 0 => .fin 1
    | 0, _ => .fin 0
    | 1, 0 => .run 0
    | 1, _ => .fin 1
    | m + 2, 0 => .run (m + 1)
    | m + 2, _ => .run m
  hq := by decide

/-- Ending 0: the machine halts.  Ending 1: a new epoch starts, with a countdown of at least 11. -/
def G : Nat → Config → Prop
  | 0, c => Halts trans c
  | _, c => ∃ m, 11 ≤ m ∧ Star trans c (X m 0)

theorem G_pre (e : Nat) (c c' : Config) (h : Star trans c c') (h' : G e c') : G e c := by
  match e with
  | 0 => exact Halts.pre h h'
  | e + 1 => obtain ⟨m, g, h'⟩ := h'; exact ⟨m, g, h.trans h'⟩

/-- One row of the game. -/
theorem go {m z m' z' n' : Nat} (h : game (2 * z + 4, m) = some (n', m')) (e : n' = 2 * z' + 4) : Star trans (X m z) (X m' z') := by
  have := game_step (2 * z + 4, m) (X m z) ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩
  rw [h, e] at this
  obtain ⟨c, p, -, -, rfl⟩ := this
  exact p.star

theorem step (m z : Nat) : Does trans X G (X m z) (W.adv (.run m, z)) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, z = 2 * k ∨ z = 2 * k + 1 := ⟨z / 2, by omega⟩
  · have hz : (2 * (2 * k) + 4) % 4 = 0 := by omega
    rcases m with _ | _ | m <;> simp only [Walk.adv, W, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, Does]
    · exact ⟨_, by omega, go (m' := 3 * (2 * (2 * k) + 4) / 2 + 5) (by simp only [game]; rw [ite_eq_left hz]) rfl⟩
    · exact go (by simp only [game]; rw [ite_eq_left hz]) (by omega)
    · exact go (by simp only [game]; rw [ite_eq_left hz]) (by omega)
  · have hz : ¬ (2 * (2 * k + 1) + 4) % 4 = 0 := by omega
    rcases m with _ | _ | m <;> simp only [Walk.adv, W, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, Does]
    · have := game_step (2 * (2 * k + 1) + 4, 0) (X 0 (2 * k + 1)) ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩
      simp only [game] at this
      rwa [ite_eq_right hz] at this
    · exact ⟨_, by omega, go (m' := 3 * (2 * (2 * k + 1) + 4) / 2 + 6) (by simp only [game]; rw [ite_eq_right hz]) rfl⟩
    · exact go (by simp only [game]; rw [ite_eq_right hz]) (by omega)

/-- The halting starts among `2^j`, by the fuel: `6 cnt = 2 2^j + (-1)^z 2^(j - z)`. -/
theorem cnt_halt : ∀ j z, z + 1 ≤ j → 6 * (W.cnt 0 j (.run z) : Int) = 2 * 2 ^ j + (-1) ^ z * 2 ^ (j - z)
  | j + 1, 0, _ => by
    have h : W.cnt 0 (j + 1) (.run 0) = 2 ^ j := by cases j <;> simp [Walk.cnt, S, W]
    rw [h]; push_cast; simp only [Int.pow_succ]; omega
  | j + 2, 1, _ => by
    have h : W.cnt 0 (j + 2) (.run 1) = W.cnt 0 (j + 1) (.run 0) := by simp [Walk.cnt, S, W]
    have := cnt_halt (j + 1) 0 (by omega)
    rw [h, this, show j + 2 - 1 = j + 1 by omega]; simp only [Int.pow_succ, Nat.sub_zero, Int.pow_zero]; omega
  | j + 1, z + 2, hz => by
    have h : W.cnt 0 (j + 1) (.run (z + 2)) = W.cnt 0 j (.run (z + 1)) + W.cnt 0 j (.run z) := by
      simp [Walk.cnt, S, W]
    have h₁ := cnt_halt j (z + 1) (by omega)
    have h₂ := cnt_halt j z (by omega)
    rw [h, show j + 1 - (z + 2) = j - (z + 1) by omega]
    rw [show j - z = j - (z + 1) + 1 by omega] at h₂
    push_cast
    simp only [Int.pow_succ] at *
    grind

theorem cnt_new : ∀ j z, z + 1 ≤ j → W.cnt 0 j (.run z) + W.cnt 1 j (.run z) = 2 ^ j
  | j + 1, 0, _ => by cases j <;> simp [Walk.cnt, S, W] <;> omega
  | j + 2, 1, _ => by
    have := cnt_new (j + 1) 0 (by omega)
    have h : ∀ e, W.cnt e (j + 2) (.run 1) = W.cnt e (j + 1) (.run 0) + if 1 = e then 2 ^ (j + 1) else 0 := by
      intro e; simp [Walk.cnt, S, W]
    rw [h, h, Nat.pow_succ 2 (j + 1)]; simp; omega
  | j + 1, z + 2, hz => by
    have h : ∀ e, W.cnt e (j + 1) (.run (z + 2)) = W.cnt e j (.run (z + 1)) + W.cnt e j (.run z) := by
      intro e; simp [Walk.cnt, S, W]
    have h₁ := cnt_new j (z + 1) (by omega)
    have h₂ := cnt_new j z (by omega)
    rw [h, h, Nat.pow_succ]; omega

/-- **The exact share.**  Of any `2^j` values of `z` in a row (`j > m`), exactly `(2 2^j + (-1)^m 2^(j - m)) / 6` halt from `X(2 z + 4, m)` at the
end of the epoch: the share is `1/3 + (-1/2)^m / 6`. -/
theorem share (j m β : Nat) (hm : m + 1 ≤ j) :
    6 * (S (2 ^ j) (fun t => ind 0 (W.advs j (.run m, t + β)).1) : Int) = 2 * 2 ^ j + (-1) ^ m * 2 ^ (j - m) := by
  rw [← cnt_halt j m hm, ← count (W := W) (fair_two rfl rfl) 0 j m β]; rfl

/-- The ending of the walk is what the machine does. -/
theorem fate (e j m z : Nat) (h : (W.advs j (.run m, z)).1 = .fin e) : G e (X m z) := by
  have := follow G_pre step j m z
  revert h this
  generalize W.advs j (.run m, z) = x
  obtain ⟨d, n⟩ := x
  rintro rfl h
  exact h

/-- **Both endings occur for every countdown**, and among any `2^(m + 1)` values of `z` in a row: a halt, and a new epoch. -/
theorem both_ends (z β : Nat) : (∃ k, β ≤ k ∧ k < β + 2 ^ (z + 1) ∧ Halts trans (X z k)) ∧
    ∃ k, β ≤ k ∧ k < β + 2 ^ (z + 1) ∧ ∃ m, 11 ≤ m ∧ Star trans (X z k) (X m 0) := by
  have h₁ := cnt_halt (z + 1) z (Nat.le_refl _)
  have h₂ := cnt_new (z + 1) z (Nat.le_refl _)
  have hp : (0 : Int) < 2 ^ z := Int.pow_pos (by decide)
  have hs : (-1 : Int) ^ z = 1 ∨ (-1 : Int) ^ z = -1 := by
    clear h₁ h₂ hp
    induction z with
    | zero => exact .inl rfl
    | succ z ih => rw [Int.pow_succ]; omega
  rw [show z + 1 - z = 1 by omega, Int.pow_succ] at h₁
  rw [Nat.pow_succ] at h₂
  have h₃ : ((2 ^ z : Nat) : Int) = 2 ^ z := by push_cast; rfl
  have hz : z = 0 ∨ (2 : Int) ≤ 2 ^ z := by
    cases z with
    | zero => exact .inl rfl
    | succ z => right; rw [Int.pow_succ]; have : (0 : Int) < 2 ^ z := Int.pow_pos (by decide); omega
  constructor
  · obtain ⟨t, l, h⟩ := some_start (W := W) (fair_two rfl rfl) (e := 0) (k := z + 1) (f := z) β (by
      rcases hs with hs | hs <;> rw [hs] at h₁ <;> rcases hz with rfl | hz <;> first | omega | (simp at h₁ hs; omega))
    exact ⟨_, Nat.le_add_left _ _, by rw [Nat.add_comm]; exact Nat.add_lt_add_left l β, fate 0 _ _ _ h⟩
  · obtain ⟨t, l, h⟩ := some_start (W := W) (fair_two rfl rfl) (e := 1) (k := z + 1) (f := z) β (by
      rcases hs with hs | hs <;> rw [hs] at h₁ <;> rcases hz with rfl | hz <;> first | omega | (simp at h₁ hs h₂ h₃; omega))
    exact ⟨_, Nat.le_add_left _ _, by rw [Nat.add_comm]; exact Nat.add_lt_add_left l β, fate 1 _ _ _ h⟩

/-! ## Every epoch reads the same orbit -/

/-- The number `z` after `t` turns of an epoch from `n = 4`: 0, 3, 8, 15, 26, 42, 66, ... -/
def num : Nat → Nat
  | 0 => 0
  | t + 1 => 3 * (num t / 2) + 2 * (num t % 2) + 3

/-- What the first `t` turns take off the countdown: 0, 1, 3, 4, 6, 7, 8, ... -/
def cost : Nat → Nat
  | 0 => 0
  | t + 1 => cost t + 1 + num t % 2

/-- **The epoch follows `num` while the countdown lasts.** -/
theorem reads (m : Nat) : ∀ t, cost t ≤ m → Star trans (X m 0) (X (m - cost t) (num t))
  | 0, _ => Star.refl _
  | t + 1, h => by
    rw [cost] at h
    refine (reads m t (by omega)).trans ?_
    have s := step (m - cost t) (num t)
    rw [show m - cost (t + 1) = m - cost t - (1 + num t % 2) by rw [cost]; omega]
    generalize hf : m - cost t = f at *
    simp only [num]
    rcases Nat.mod_two_eq_zero_or_one (num t) with e | e <;> rw [e] at h ⊢ <;> rcases f with _ | _ | f <;>
      first | omega | (simp only [Walk.adv, W, e, Does] at s; exact s)

/-- **An epoch halts** if its countdown is `cost t` and `num t` is odd. -/
theorem halts_of {t : Nat} (h : num t % 2 = 1) : Halts trans (X (cost t) 0) := by
  have r := reads (cost t) t (Nat.le_refl _)
  rw [Nat.sub_self] at r
  have s := step 0 (num t)
  simp only [Walk.adv, W, h, Does] at s
  exact Halts.pre r s

/-- **It starts a new one** from `3 num t + 11` if `num t` is even. -/
theorem next_of_even {t : Nat} (h : num t % 2 = 0) : Star trans (X (cost t) 0) (X (3 * num t + 11) 0) := by
  have r := reads (cost t) t (Nat.le_refl _)
  rw [Nat.sub_self] at r
  exact r.trans (go (m' := 3 * num t + 11) (n' := 4) (by
    simp only [game]; rw [ite_eq_left (by omega)]; congr 2; omega) rfl)

/-- It also starts a new one if the countdown is `cost t + 1` and `num t` is odd. -/
theorem next_of_odd {t : Nat} (h : num t % 2 = 1) : Star trans (X (cost t + 1) 0) (X (3 * num t + 12) 0) := by
  have r := reads (cost t + 1) t (Nat.le_succ _)
  rw [Nat.add_sub_cancel_left] at r
  exact r.trans (go (m' := 3 * num t + 12) (n' := 4) (by
    simp only [game]; rw [ite_eq_right (by omega)]; congr 2; omega) rfl)

/-- Every countdown is one of these. -/
theorem cover : ∀ m, ∃ t, cost t = m ∨ (cost t + 1 = m ∧ num t % 2 = 1)
  | 0 => ⟨0, .inl rfl⟩
  | m + 1 => by
    obtain ⟨t, h | ⟨h, e⟩⟩ := cover m
    · rcases Nat.mod_two_eq_zero_or_one (num t) with e | e
      · exact ⟨t + 1, .inl (by rw [cost]; omega)⟩
      · exact ⟨t, .inr ⟨by omega, e⟩⟩
    · exact ⟨t + 1, .inl (by rw [cost]; omega)⟩

#print axioms halts_of
#print axioms cover
#print axioms share
#print axioms fate
#print axioms both_ends

end H24009.Share
