import Map
import TM.FairShare

/-!
# How a cycle ends: a halt for exactly `(1 - (-2/3)^m) / 5` of all starts

From `P m n` with `n = 3 k + 3 + r` the stack `m` loses 1 word when `r = 0` and 2 when `r = 1, 2`; at `m = 1` the machine halts
if `r = 1` (`next`, Map.lean).  The remainders are exact dice over any `3^j` values of `n` in a row (`TM.FairShare`), so
the number of halting starts is known exactly (`share`), and both endings occur for every stack (`both_ends`).

A cycle that reaches an empty stack cannot halt any more before the stack is rebuilt (`next 0 n` is never `none`).
-/

namespace H166535.Share

open TM FairShare

/-- The number is `n - 3`, the supply is `m`. -/
def W : Walk where
  q := 3
  p := 8
  A := fun _ r => if r = 0 then 16 else if r = 1 then 26 else 32
  out := fun m r => match m, r with
    | 0, _ => .fin 1
    | 1, 0 => .fin 1
    | 1, 1 => .fin 0
    | 1, _ => .fin 1
    | m + 2, 0 => .run (m + 1)
    | m + 2, _ => .run m
  hq := by decide

/-- Ending 0: the machine halts.  Ending 1: the stack is empty, or a new stack starts. -/
def G : Nat → Config → Prop
  | 0, c => Halts trans c
  | _, c => (∃ n, Star trans c (P 0 (n + 3))) ∨ ∃ m, Star trans c (P m 5)

theorem G_pre (e : Nat) (c c' : Config) (h : Star trans c c') (h' : G e c') : G e c := by
  match e with
  | 0 => exact Halts.pre h h'
  | e + 1 =>
    rcases h' with ⟨z, h'⟩ | ⟨z, h'⟩
    · exact .inl ⟨z, h.trans h'⟩
    · exact .inr ⟨z, h.trans h'⟩

theorem go {c c' : Config} (h : Reach c c') : Star trans c c' := let ⟨t, _, h⟩ := h; ⟨t, h⟩

theorem step (m n : Nat) : Does trans (fun m n => P m (n + 3)) G (P m (n + 3)) (W.adv (.run m, n)) := by
  have n1 : ∀ {m' n'}, next m (n + 3) = some (m', n') → Star trans (P m (n + 3)) (P m' n') := fun h =>
    go (next_reach _ _ _ _ h)
  have e₁ : ¬ n + 3 < 3 := by omega
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hn | hn | hn <;> rcases m with _ | _ | m <;>
    simp only [Walk.adv, W, hn, Does]
  · exact .inl ⟨n, Star.refl _⟩
  · exact .inl ⟨8 * (n / 3) + 16, n1 (by simp [next, hn])⟩
  · exact n1 (by simp [next, hn])
  · exact .inl ⟨n, Star.refl _⟩
  · have := halts_P1 (n / 3)
    rw [show 3 * (n / 3) + 4 = n + 3 by omega] at this; exact this
  · exact n1 (by simp [next, hn])
  · exact .inl ⟨n, Star.refl _⟩
  · exact .inr ⟨2 * (n / 3) + 8, n1 (by simp [next, hn])⟩
  · exact n1 (by simp [next, hn])

theorem cnt_step (e j m : Nat) : W.cnt e (j + 1) (.run (m + 2)) = W.cnt e j (.run (m + 1)) + 2 * W.cnt e j (.run m) := by
  simp [Walk.cnt, S, W]; omega

theorem cnt_halt : ∀ j m, m ≤ j → 5 * (W.cnt 0 j (.run m) : Int) = 3 ^ j - (-2) ^ m * 3 ^ (j - m)
  | j, 0, _ => by
    have h : W.cnt 0 j (.run 0) = 0 := by cases j <;> simp [Walk.cnt, S, W]
    rw [h]; simp
  | j + 1, 1, _ => by
    have h : W.cnt 0 (j + 1) (.run 1) = 3 ^ j := by cases j <;> simp [Walk.cnt, S, W]
    rw [h]; push_cast; simp only [Int.pow_succ]; omega
  | j + 1, m + 2, h => by
    have h₁ := cnt_halt j (m + 1) (by omega)
    have h₂ := cnt_halt j m (by omega)
    rw [cnt_step, show j + 1 - (m + 2) = j - (m + 1) by omega]
    rw [show j - m = j - (m + 1) + 1 by omega] at h₂
    push_cast
    simp only [Int.pow_succ] at *
    grind

theorem cnt_new : ∀ j m, m + 1 ≤ j → W.cnt 0 j (.run m) + W.cnt 1 j (.run m) = 3 ^ j
  | j + 1, 0, _ => by cases j <;> simp [Walk.cnt, S, W] <;> omega
  | j + 1, 1, _ => by cases j <;> simp [Walk.cnt, S, W] <;> omega
  | j + 1, m + 2, h => by
    have h₁ := cnt_new j (m + 1) (by omega)
    have h₂ := cnt_new j m (by omega)
    rw [cnt_step, cnt_step, Nat.pow_succ]; omega

/-- **The exact share.**  Of any `3^j` values of `n ≥ 3` in a row (`j ≥ m`), exactly `(3^j - (-2)^m 3^(j - m)) / 5` lead to
a halt at the end of the cycle with stack `m`: the share is `(1 - (-2/3)^m) / 5`. -/
theorem share (j m β : Nat) (h : m ≤ j) :
    5 * (S (3 ^ j) (fun t => ind 0 (W.advs j (.run m, t + β)).1) : Int) = 3 ^ j - (-2) ^ m * 3 ^ (j - m) := by
  rw [← cnt_halt j m h, ← count (W := W) (fair_three rfl (by decide)) 0 j m β]; rfl

theorem fate (e j m n : Nat) (h : (W.advs j (.run m, n)).1 = .fin e) : G e (P m (n + 3)) := by
  have := follow G_pre step j m n
  revert h this
  generalize W.advs j (.run m, n) = x
  obtain ⟨d, n⟩ := x
  rintro rfl h
  exact h

theorem pos_halt : ∀ j m, m + 1 ≤ j → 0 < W.cnt 0 (j + 1) (.run (m + 1)) ∧ 0 < W.cnt 1 (j + 1) (.run (m + 1))
  | j + 1, 0, _ => by
    have : 0 < 3 ^ (j + 1) := Nat.pow_pos (by decide)
    simp [Walk.cnt, S, W]; omega
  | j + 1, m + 1, h => by
    have := pos_halt j m (by omega)
    rw [cnt_step, cnt_step]; omega

/-- **Both endings occur for every stack `m ≥ 1`**, and for arbitrarily large `n`. -/
theorem both_ends (m β : Nat) (hm : 1 ≤ m) : (∃ n, β ≤ n ∧ Halts trans (P m (n + 3))) ∧
    ∃ n, β ≤ n ∧ ((∃ n', Star trans (P m (n + 3)) (P 0 (n' + 3))) ∨ ∃ m', Star trans (P m (n + 3)) (P m' 5)) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := pos_halt (m + 1) m (Nat.le_refl _)
  obtain ⟨t, -, h₁⟩ := some_start (W := W) (fair_three rfl (by decide)) β h.1
  obtain ⟨u, -, h₂⟩ := some_start (W := W) (fair_three rfl (by decide)) β h.2
  exact ⟨⟨_, Nat.le_add_left _ _, fate 0 _ _ _ h₁⟩, _, Nat.le_add_left _ _, fate 1 _ _ _ h₂⟩

end H166535.Share
