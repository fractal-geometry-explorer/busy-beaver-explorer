import Map
import TM.FairShare

/-!
# How a budget ends: a halt for exactly one start in four

Every phase costs two pairs of the budget `c` (`next`, Map.lean).  With one pair left the machine halts if the first block is odd
and the second block then is even.  The parities are exact coin flips over any `2^j` values of the first block in a
row (`TM.FairShare`), so exactly a quarter of the starts halt (`share`), and both endings occur for every budget
(`both_ends`).
-/

namespace H20053.Share

open TM FairShare

/-- Supply 0, 1: the first block is 1, one pair is left, and the second block decides.  Supply 2: one pair, taken from the
suffix.  Supply `c + 2`: `c` pairs. -/
def W : Walk where
  q := 2
  p := 3
  A := fun f r => if f = 2 then 8 else if f = 3 then 5 else if r = 1 then 7 else 6
  out := fun f r => match f, r with
    | 0, 0 | 1, 0 => .fin 0
    | 0, _ | 1, _ => .fin 1
    | 2, 0 => .fin 1
    | 2, _ => .run 1
    | 3, 0 => .fin 1
    | 3, _ => .run 0
    | f + 4, _ => .run (f + 2)
  hq := by decide

def C (k : Nat) : Nat → Nat → Config
  | 0, n => X 1 (n + 2) 1 (k + 1)
  | 1, n => X 1 (n + 2) 1 k
  | 2, a => X a 10 1 k
  | c + 3, a => X a 7 (c + 1) (k + 1)

/-- Ending 0: the machine halts.  Ending 1: the budget is refilled from the second block. -/
def G : Nat → Config → Prop
  | 0, c => Halts trans c
  | _, c => ∃ c' k', Star trans c (X 2 1 c' k') ∨ Star trans c (X 5 4 c' k') ∨ Star trans c (X 1 1 c' k')

theorem G_pre (e : Nat) (c c' : Config) (h : Star trans c c') (h' : G e c') : G e c := by
  match e with
  | 0 => exact Halts.pre h h'
  | e + 1 => obtain ⟨x, y, h' | h' | h'⟩ := h' <;> exact ⟨x, y, by simp only [h.trans h', true_or, or_true]⟩

theorem go {a b c k a' b' c' k' : Nat} (h : next a b c k = .ok a' b' c' k') :
    Star trans (X a b c k) (X a' b' c' k') := let ⟨n, _, hn⟩ := next_ok h; ⟨n, hn⟩

theorem drain (r c k : Nat) (hr : r = 0 ∨ r = 1) : ∀ i b, Star trans (X (2 * i + r) b (c + 1) k) (X r (b + 3 * i) (c + 1) k)
  | 0, b => by rw [show 2 * 0 + r = r by omega]; exact Star.refl _
  | i + 1, b => by
    refine (go (a' := 2 * i + r) (b' := b + 3) (c' := c + 1) (k' := k) ?_).trans ?_
    · rcases hr with rfl | rfl
      · cases i with
        | zero => rfl
        | succ i => rw [show 2 * (i + 1 + 1) + 0 = 2 * i + 4 by omega]; rfl
      · cases i with
        | zero => rfl
        | succ i => rw [show 2 * (i + 1 + 1) + 1 = (2 * i + 1) + 4 by omega]; rfl
    · rw [show b + 3 * (i + 1) = b + 3 + 3 * i by omega]; exact drain r c k hr i (b + 3)

/-- The end of a phase with at least two pairs. -/
theorem next_one (b c k : Nat) : next 1 (b + 3) (c + 2) k = land (b + 3) c k := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b <;> rfl

theorem next_zero (b c k : Nat) : next 0 (b + 3) (c + 2) k = land (b + 2) c k := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b <;> rfl

theorem land_C (B f k : Nat) : ∃ a' b' c' k', land B f (k + 1) = .ok a' b' c' k' ∧ C k (f + 2) B = X a' b' c' k' := by
  cases f with
  | zero => exact ⟨B, 10, 1, k, rfl, rfl⟩
  | succ f => exact ⟨B, 7, f + 1, k + 1, rfl, rfl⟩

theorem refill (b k : Nat) (hb : b = 10 ∨ 5 ≤ b ∧ b % 2 = 1 ∨ 10 ≤ b) {c : Config} (h : Star trans c (X 0 b 1 k)) : G 1 c := by
  by_cases h2 : b % 2 = 0
  · exact ⟨b / 2 - 3, k + 1, .inr (.inl (h.trans (go (by simp [next, h2]; omega))))⟩
  · exact ⟨b / 2, k + 1, .inr (.inr (h.trans (go (by simp [next, show b % 2 = 1 by omega]; omega))))⟩

theorem last (b k : Nat) : G (b % 2) (X 1 (b + 2) 1 k) := by
  rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h | h <;> rw [h]
  · exact next_halt (by simp [next, h])
  · exact ⟨(b + 2) / 2, k + 1, .inl (go (by simp [next, h]; omega))⟩

theorem step (k f n : Nat) : Does trans (C k) G (C k f n) (W.adv (.run f, n)) := by
  obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i ∨ n = 2 * i + 1 := ⟨n / 2, by omega⟩
  · rcases f with _ | _ | _ | _ | f <;>
      simp only [Walk.adv, W, Does, Nat.mul_mod_right, show 2 * i / 2 = i by omega]
    · have := last (2 * i) (k + 1); rwa [Nat.mul_mod_right] at this
    · have := last (2 * i) k; rwa [Nat.mul_mod_right] at this
    · exact refill (10 + 3 * i) k (by omega) (drain 0 0 k (.inl rfl) i 10)
    · exact refill (7 + 3 * i) (k + 1) (by omega) (drain 0 0 (k + 1) (.inl rfl) i 7)
    · obtain ⟨a', b', c', k', h₁, h₂⟩ := land_C (3 * i + 6) f k
      show Star trans _ (C k (f + 2) (3 * i + 6))
      rw [h₂]
      refine (drain 0 (f + 1) (k + 1) (.inl rfl) i 7).trans (go ?_)
      rw [show 7 + 3 * i = 3 * i + 4 + 3 by omega, next_zero]; exact h₁
  · rcases f with _ | _ | _ | _ | f <;>
      simp only [Walk.adv, W, Does, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
    · have := last (2 * i + 1) (k + 1); rwa [show (2 * i + 1) % 2 = 1 by omega] at this
    · have := last (2 * i + 1) k; rwa [show (2 * i + 1) % 2 = 1 by omega] at this
    · have := drain 1 0 k (.inr rfl) i 10
      rw [show 10 + 3 * i = 3 * i + 8 + 2 by omega] at this; exact this
    · have := drain 1 0 (k + 1) (.inr rfl) i 7
      rw [show 7 + 3 * i = 3 * i + 5 + 2 by omega] at this; exact this
    · obtain ⟨a', b', c', k', h₁, h₂⟩ := land_C (3 * i + 7) f k
      show Star trans _ (C k (f + 2) (3 * i + 7))
      rw [h₂]
      refine (drain 1 (f + 1) (k + 1) (.inr rfl) i 7).trans (go ?_)
      rw [show 7 + 3 * i = 3 * i + 4 + 3 by omega, next_one]; exact h₁

theorem cnt_quarter : ∀ j f, f / 2 + 2 ≤ j → 4 * W.cnt 0 j (.run (f + 2)) = 2 ^ j ∧ 4 * W.cnt 1 j (.run (f + 2)) = 3 * 2 ^ j
  | j + 2, 0, _ | j + 2, 1, _ => by cases j <;> simp [Walk.cnt, S, W, Nat.pow_succ] <;> omega
  | j + 1, f + 2, h => by
    have ih := cnt_quarter j f (by omega)
    have h : ∀ e, W.cnt e (j + 1) (.run (f + 2 + 2)) = 2 * W.cnt e j (.run (f + 2)) := by
      intro e; simp [Walk.cnt, S, W]; omega
    rw [h, h, Nat.pow_succ]; omega

/-- **Exactly one in four**: of any `2^j` first blocks in a row (`2 j ≥ c + 3`), a quarter halt when the budget `c` is used up,
and three quarters refill the budget (`c ≥ 1`; for `c = 0` the row is that of the pair taken from the suffix). -/
theorem share (j c β : Nat) (h : c + 3 ≤ 2 * j) :
    4 * S (2 ^ j) (fun t => ind 0 (W.advs j (.run (c + 2), t + β)).1) = 2 ^ j ∧
    4 * S (2 ^ j) (fun t => ind 1 (W.advs j (.run (c + 2), t + β)).1) = 3 * 2 ^ j := by
  have h₁ := fun e => count (W := W) (fair_two rfl rfl) e j (c + 2) β
  have h₂ := cnt_quarter j c (by omega)
  exact ⟨(congrArg (4 * ·) (h₁ 0)).trans h₂.1, (congrArg (4 * ·) (h₁ 1)).trans h₂.2⟩

theorem fate (k e j f n : Nat) (h : (W.advs j (.run f, n)).1 = .fin e) : G e (C k f n) := by
  have := follow G_pre (step k) j f n
  revert h this
  generalize W.advs j (.run f, n) = x
  obtain ⟨d, n⟩ := x
  rintro rfl h
  exact h

/-- **Both endings occur for every budget `c ≥ 1`**, for arbitrarily large first blocks. -/
theorem both_ends (c k β : Nat) (hc : 1 ≤ c) : (∃ a, β ≤ a ∧ Halts trans (X a 7 c (k + 1))) ∧
    ∃ a, β ≤ a ∧ G 1 (X a 7 c (k + 1)) := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have h := cnt_quarter (c + 3) (c + 1) (by omega)
  have hp : 0 < 2 ^ (c + 3) := Nat.pow_pos (by decide)
  obtain ⟨t, -, h₁⟩ := some_start (W := W) (fair_two rfl rfl) (e := 0) (k := c + 3) (f := c + 1 + 2) β (by omega)
  obtain ⟨u, -, h₂⟩ := some_start (W := W) (fair_two rfl rfl) (e := 1) (k := c + 3) (f := c + 1 + 2) β (by omega)
  exact ⟨⟨_, Nat.le_add_left _ _, fate k 0 _ _ _ h₁⟩, _, Nat.le_add_left _ _, fate k 1 _ _ _ h₂⟩

end H20053.Share
