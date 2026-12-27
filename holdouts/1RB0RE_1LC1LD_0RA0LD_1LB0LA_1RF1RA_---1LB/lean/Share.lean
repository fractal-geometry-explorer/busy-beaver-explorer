import Macro
import TM.FairShare

/-!
# How a round ends: a halt for the share `1/3 + (-1/2)^z / 6` of all starts

`D(k, 0, z)` pays 1 unit of fuel when `k` is even and 2 when `k` is odd (`next`, Macro.lean).  With no fuel left it halts
if `k` is odd; otherwise the round ends with new fuel.  The parities are exact coin flips over any `2^j` values of `k` in
a row (`TM.FairShare`), so the number of halting starts is known exactly (`share`), and both endings occur for every `z`
(`both_ends`).
-/

namespace H48709.Share

open TM FairShare

def W : Walk where
  q := 2
  p := 3
  A := fun _ r => if r = 0 then 1 else 4
  out := fun z r => match z, r with
    | 0, 0 => .fin 1
    | 0, _ => .fin 0
    | 1, 0 => .run 0
    | 1, _ => .fin 1
    | z + 2, 0 => .run (z + 1)
    | z + 2, _ => .run z
  hq := by decide

/-- Ending 0: the machine halts.  Ending 1: a new round starts, with fuel. -/
def G : Nat → Config → Prop
  | 0, c => Halts trans c
  | _, c => ∃ z, Star trans c (Dc 0 0 z)

theorem G_pre (e : Nat) (c c' : Config) (h : Star trans c c') (h' : G e c') : G e c := by
  match e with
  | 0 => exact Halts.pre h h'
  | e + 1 => obtain ⟨z, h'⟩ := h'; exact ⟨z, h.trans h'⟩

theorem step (z k : Nat) : Does trans (fun z k => Dc k 0 z) G (Dc k 0 z) (W.adv (.run z, k)) := by
  obtain ⟨h₁, h₂⟩ := round k z
  have go : ∀ {k' z'}, next k z = some (k', z') → Star trans (Dc k 0 z) (Dc k' 0 z') := fun h =>
    let ⟨n, _, hn⟩ := h₁ _ _ h; ⟨n, hn⟩
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> rcases z with _ | _ | z <;>
    simp only [Walk.adv, W, hk, Does]
  · exact ⟨_, go (by simp [next, hk]; rfl)⟩
  · exact go (by simp [next, hk])
  · exact go (by simp [next, hk])
  · exact h₂ (by simp [next, hk])
  · exact ⟨_, go (by simp [next, hk]; rfl)⟩
  · exact go (by simp [next, hk])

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

/-- **The exact share.**  Of any `2^j` values of `k` in a row (`j > z`), exactly `(2 2^j + (-1)^z 2^(j - z)) / 6` lead to a
halt at the end of the round with fuel `z`: the share is `1/3 + (-1/2)^z / 6`. -/
theorem share (j z β : Nat) (hz : z + 1 ≤ j) :
    6 * (S (2 ^ j) (fun t => ind 0 (W.advs j (.run z, t + β)).1) : Int) = 2 * 2 ^ j + (-1) ^ z * 2 ^ (j - z) := by
  rw [← cnt_halt j z hz, ← count (W := W) (fair_two rfl rfl) 0 j z β]; rfl

theorem fate (e j z k : Nat) (h : (W.advs j (.run z, k)).1 = .fin e) : G e (Dc k 0 z) := by
  have := follow G_pre step j z k
  revert h this
  generalize W.advs j (.run z, k) = x
  obtain ⟨d, n⟩ := x
  rintro rfl h
  exact h

/-- **Both endings occur for every fuel**, and among any `2^(z + 1)` values of `k` in a row: a halt, and a new round. -/
theorem both_ends (z β : Nat) : (∃ k, β ≤ k ∧ Halts trans (Dc k 0 z)) ∧
    ∃ k, β ≤ k ∧ ∃ z', Star trans (Dc k 0 z) (Dc 0 0 z') := by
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
  · obtain ⟨t, -, h⟩ := some_start (W := W) (fair_two rfl rfl) (e := 0) (k := z + 1) (f := z) β (by
      rcases hs with hs | hs <;> rw [hs] at h₁ <;> rcases hz with rfl | hz <;> first | omega | (simp at h₁ hs; omega))
    exact ⟨_, Nat.le_add_left _ _, fate 0 _ _ _ h⟩
  · obtain ⟨t, -, h⟩ := some_start (W := W) (fair_two rfl rfl) (e := 1) (k := z + 1) (f := z) β (by
      rcases hs with hs | hs <;> rw [hs] at h₁ <;> rcases hz with rfl | hz <;> first | omega | (simp at h₁ hs h₂ h₃; omega))
    exact ⟨_, Nat.le_add_left _ _, fate 1 _ _ _ h⟩

end H48709.Share
