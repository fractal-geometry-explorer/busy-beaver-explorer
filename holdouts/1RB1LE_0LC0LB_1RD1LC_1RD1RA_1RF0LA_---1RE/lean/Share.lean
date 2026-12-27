import DMMap
import TM.FairShare

/-!
# How an epoch ends: a halt for 1/5, an endless run right for 3/10, a new epoch for 1/2

From `A 1 c d` the countdown `d` loses 2 when `c` is even and 3 when `c` is odd (`step`).  At the end the parity of
`c` decides: `d = 0`: runs right for ever or a new epoch; `d = 1`: a new epoch or a halt.  The parities are exact coin
flips over any `2^j` values of `c` in a row (`TM.FairShare`).  The share of each ending as a function of `d` tends to
1/5, 3/10 and 1/2; the distance is known exactly in a quadratic form that halves with every unit of `d`
(`share_halt`, `share_run`).
-/

namespace H89542.Share

open TM FairShare DM

def W : Walk where
  q := 2
  p := 3
  A := fun d r => if r = 0 then 3 else if d = 2 then 4 else 5
  out := fun d r => match d, r with
    | 0, 0 => .fin 1
    | 0, _ => .fin 2
    | 1, 0 => .fin 2
    | 1, _ => .fin 0
    | 2, _ => .run 0
    | d + 3, 0 => .run (d + 1)
    | d + 3, _ => .run d
  hq := by decide

/-- Ending 0: the machine halts.  Ending 1: it runs right for ever.  Ending 2: a new epoch starts. -/
def G : Nat → Config → Prop
  | 0, c => Halts trans c
  | 1, c => ∃ a, Star c (enc (.Run a))
  | _, c => ∃ d, Star c (enc (.A 2 0 d))

theorem G_pre (e : Nat) (c c' : Config) (h : Star c c') (h' : G e c') : G e c := by
  match e with
  | 0 => exact Halts.pre h h'
  | 1 => obtain ⟨z, h'⟩ := h'; exact ⟨z, h.trans h'⟩
  | e + 2 => obtain ⟨z, h'⟩ := h'; exact ⟨z, h.trans h'⟩

theorem go {a c d a' c' d' : Nat} (h : next (.A a c d) = some (.A a' c' d')) :
    Star (enc (.A a c d)) (enc (.A a' c' d')) := by
  have hl := step_rel (.A a c d) _ rfl
  rw [h] at hl
  obtain ⟨_, h, hr⟩ := hl
  simp only [Rel] at hr
  subst hr
  exact h.star

theorem slide (r d : Nat) : ∀ i c, Star (enc (.A (2 * i + r) c d)) (enc (.A r (c + i) d))
  | 0, c => by rw [show 2 * 0 + r = r by omega]; exact Star.refl _
  | i + 1, c => by
    refine (go (a' := 2 * i + r) (c' := c + 1) (d' := d) ?_).trans ?_
    · rw [show 2 * (i + 1) + r = 2 * i + r + 2 by omega]; rfl
    · rw [show c + (i + 1) = c + 1 + i by omega]; exact slide r d i (c + 1)

theorem slide' {a r c c' d : Nat} (i : Nat) (ha : a = 2 * i + r) (hc : c' = c + i) :
    Star (enc (.A a c d)) (enc (.A r c' d)) := by subst ha hc; exact slide r d i c

theorem step (d c : Nat) : Does trans (fun d c => enc (.A 1 c d)) G (enc (.A 1 c d)) (W.adv (.run d, c)) := by
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> rcases d with _ | _ | _ | d <;>
    simp only [Walk.adv, W, hc, Does]
  · have hl := step_rel (.A 1 c 0) _ rfl
    rw [show next (.A 1 c 0) = some (.Run 1) by simp [next, hc]] at hl
    obtain ⟨_, h, a, rfl⟩ := hl
    exact ⟨a, h.star⟩
  · exact ⟨_, go (by simp [next, hc]; rfl)⟩
  · exact (go (a' := 3 * c + 7) (c' := 0) (d' := 0) (by simp [next, hc])).trans
      (slide' (3 * (c / 2) + 3) (by omega) (by simp))
  · exact (go (a' := 3 * c + 7) (c' := 0) (d' := d + 1) (by simp [next, hc])).trans
      (slide' (3 * (c / 2) + 3) (by omega) (by simp))
  · exact ⟨_, go (by simp [next, hc]; rfl)⟩
  · have h₁ := (go (a := 1) (c := c) (d := 1) (a' := 3 * c + 5) (c' := 0) (d' := 0) (by simp [next, hc])).trans
      (slide' (r := 0) (c' := 3 * (c / 2) + 4) (3 * (c / 2) + 4) (by omega) (by simp))
    exact Halts.pre h₁ (step_rel (.A 0 (3 * (c / 2) + 4) 0) _ rfl)
  · refine ((go (a := 1) (c := c) (d := 2) (a' := 3 * c + 5) (c' := 0) (d' := 1) (by simp [next, hc])).trans
      (slide' (r := 0) (c' := 3 * (c / 2) + 4) (3 * (c / 2) + 4) (by omega) (by simp))).trans ?_
    exact (go (a' := 2 * (3 * (c / 2) + 4) + 1) (c' := 0) (d' := 0) rfl).trans (slide' (3 * (c / 2) + 4) rfl (by simp))
  · refine ((go (a := 1) (c := c) (d := d + 3) (a' := 3 * c + 5) (c' := 0) (d' := d + 2) (by simp [next, hc])).trans
      (slide' (r := 0) (c' := 3 * (c / 2) + 4) (3 * (c / 2) + 4) (by omega) (by simp))).trans ?_
    exact (go (a' := 2 * (3 * (c / 2) + 4) + 1) (c' := 1) (d' := d) rfl).trans (slide' (3 * (c / 2) + 4) rfl
      (by simp; omega))

theorem cnt_step (e j d : Nat) : W.cnt e (j + 1) (.run (d + 3)) = W.cnt e j (.run (d + 1)) + W.cnt e j (.run d) := by
  simp [Walk.cnt, S, W]

theorem cnt_two (e j : Nat) : W.cnt e (j + 1) (.run 2) = 2 * W.cnt e j (.run 0) := by
  simp [Walk.cnt, S, W]; omega

/-- Once it has ended, more rounds only double the count. -/
theorem cnt_more (e : Nat) : ∀ j d, d + 1 ≤ j → W.cnt e (j + 1) (.run d) = 2 * W.cnt e j (.run d)
  | j + 1, 0, _ => by cases j <;> simp [Walk.cnt, S, W, Nat.pow_succ] <;> (repeat' split) <;> omega
  | j + 1, 1, _ => by cases j <;> simp [Walk.cnt, S, W, Nat.pow_succ] <;> (repeat' split) <;> omega
  | j + 1, 2, _ => by rw [cnt_two, cnt_two, cnt_more e j 0 (by omega)]
  | j + 1, d + 3, _ => by
    rw [cnt_step, cnt_step, cnt_more e j (d + 1) (by omega), cnt_more e j d (by omega)]; omega

/-- The counts at a fixed number of rounds: `2 x(d + 3) = x(d + 1) + x(d)`. -/
theorem cnt_rec (e : Nat) {j d : Nat} (h : d + 3 ≤ j) :
    2 * W.cnt e j (.run (d + 3)) = W.cnt e j (.run (d + 1)) + W.cnt e j (.run d) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [cnt_step, cnt_more e j (d + 1) (by omega), cnt_more e j d (by omega)]; omega

theorem base (j : Nat) : W.cnt 0 (j + 3) (.run 0) = 0 ∧ 2 * W.cnt 0 (j + 3) (.run 1) = 2 ^ (j + 3) ∧
    W.cnt 0 (j + 3) (.run 2) = 0 ∧ 2 * W.cnt 1 (j + 3) (.run 0) = 2 ^ (j + 3) ∧ W.cnt 1 (j + 3) (.run 1) = 0 ∧
    2 * W.cnt 1 (j + 3) (.run 2) = 2 ^ (j + 3) ∧ 2 * W.cnt 2 (j + 3) (.run 0) = 2 ^ (j + 3) ∧
    2 * W.cnt 2 (j + 3) (.run 1) = 2 ^ (j + 3) ∧ 2 * W.cnt 2 (j + 3) (.run 2) = 2 ^ (j + 3) := by
  simp [Walk.cnt, S, W, Nat.pow_succ]; omega

/-- `2 x(d + 2) + 2 x(d + 1) + x(d)` does not depend on `d`. -/
theorem linear (j : Nat) : ∀ d, d + 3 ≤ j →
    2 * W.cnt 0 j (.run (d + 2)) + 2 * W.cnt 0 j (.run (d + 1)) + W.cnt 0 j (.run d) = 2 ^ j ∧
    2 * (2 * W.cnt 1 j (.run (d + 2)) + 2 * W.cnt 1 j (.run (d + 1)) + W.cnt 1 j (.run d)) = 3 * 2 ^ j
  | 0, h => by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    have := base j
    simp only [Nat.zero_add]; omega
  | d + 1, h => by
    have ih := linear j d (by omega)
    have h₀ := cnt_rec 0 (j := j) (d := d) (by omega)
    have h₁ := cnt_rec 1 (j := j) (d := d) (by omega)
    rw [show d + 1 + 2 = d + 3 by omega, show d + 1 + 1 = d + 2 by omega]
    omega

/-- One step of a form that halves. -/
theorem halve {x y z : Int} (h : 2 * z + 2 * y + x = 0) :
    2 * (2 * (z * z) + 2 * (z * y) + y * y) = 2 * (y * y) + 2 * (y * x) + x * x := by
  obtain rfl : x = -(2 * z + 2 * y) := by omega
  grind

/-- **The share of halts tends to 1/5.**  Let `u d = 5 h(d) - 2^j`, where `h(d)` of `2^j` starts in a row halt at the end
of a countdown from `d`.  Then `2^(d + 1) (2 u(d + 1)^2 + 2 u(d + 1) u(d) + u(d)^2) = 5 (2^j)^2`. -/
theorem form_halt (j : Nat) : ∀ d, d + 2 ≤ j → 3 ≤ j → ∀ x y : Int, x = 5 * (W.cnt 0 j (.run d) : Int) - 2 ^ j →
    y = 5 * (W.cnt 0 j (.run (d + 1)) : Int) - 2 ^ j →
    2 ^ (d + 1) * (2 * (y * y) + 2 * (y * x) + x * x) = 5 * ((2 : Int) ^ j * 2 ^ j)
  | 0, _, h3, x, y, hx, hy => by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    have := base j
    have e : ((2 ^ (j + 3) : Nat) : Int) = 2 ^ (j + 3) := by push_cast; rfl
    generalize (2 : Int) ^ (j + 3) = N at *
    have h₁ : x = -N := by simp only [this.1] at hx; omega
    have h₂ : 2 * y = 3 * N := by simp only [Nat.zero_add] at hy; omega
    subst h₁
    simp only [Nat.zero_add, Int.pow_succ, Int.pow_zero]
    grind
  | d + 1, h, h3, x, y, hx, hy => by
    have ih := form_halt j d (by omega) h3 _ _ rfl rfl
    have hl := (linear j d (by omega)).1
    have e : ((2 ^ j : Nat) : Int) = 2 ^ j := by push_cast; rfl
    rw [← hx] at ih
    rw [← ih, Int.pow_succ, Int.mul_assoc]
    congr 1
    refine halve ?_
    rw [hx, hy, show d + 1 + 1 = d + 2 by omega]
    omega

/-- The same for the endless run right: its share tends to 3/10. -/
theorem form_run (j : Nat) : ∀ d, d + 2 ≤ j → 3 ≤ j → ∀ x y : Int, x = 10 * (W.cnt 1 j (.run d) : Int) - 3 * 2 ^ j →
    y = 10 * (W.cnt 1 j (.run (d + 1)) : Int) - 3 * 2 ^ j →
    2 ^ (d + 1) * (2 * (y * y) + 2 * (y * x) + x * x) = 20 * ((2 : Int) ^ j * 2 ^ j)
  | 0, _, h3, x, y, hx, hy => by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    have := base j
    have e : ((2 ^ (j + 3) : Nat) : Int) = 2 ^ (j + 3) := by push_cast; rfl
    generalize (2 : Int) ^ (j + 3) = N at *
    have h₁ : x = 2 * N := by omega
    have h₂ : y = -(3 * N) := by simp only [Nat.zero_add, this.2.2.2.2.1] at hy; omega
    subst h₁ h₂
    simp only [Nat.zero_add, Int.pow_succ, Int.pow_zero]
    grind
  | d + 1, h, h3, x, y, hx, hy => by
    have ih := form_run j d (by omega) h3 _ _ rfl rfl
    have hl := (linear j d (by omega)).2
    have e : ((2 ^ j : Nat) : Int) = 2 ^ j := by push_cast; rfl
    rw [← hx] at ih
    rw [← ih, Int.pow_succ, Int.mul_assoc]
    congr 1
    refine halve ?_
    rw [hx, hy, show d + 1 + 1 = d + 2 by omega]
    omega

theorem below {d : Nat} {x y c : Int} (h : 2 ^ (d + 1) * (2 * (y * y) + 2 * (y * x) + x * x) = c) :
    2 ^ (d + 1) * (y * y) ≤ c := by
  rw [← h]
  refine Int.mul_le_mul_of_nonneg_left ?_ (Int.pow_nonneg (by decide))
  have : 0 ≤ (y + x) * (y + x) := by
    rcases Int.le_total 0 (y + x) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  grind

/-- **The share of halts is 1/5 up to `1 / sqrt(5 2^d)`**: of any `2^j` values of `c` in a row (`j > d ≥ 1`), if `h` halt at the end of
the countdown from `d`, then `2^d (5 h - 2^j)^2 ≤ 5 (2^j)^2`. -/
theorem share_halt (j d β : Nat) (h : d + 2 ≤ j) (h3 : 3 ≤ j) (u : Int)
    (hu : u = 5 * (S (2 ^ j) (fun t => ind 0 (W.advs j (.run (d + 1), t + β)).1) : Int) - 2 ^ j) :
    2 ^ (d + 1) * (u * u) ≤ 5 * ((2 : Int) ^ j * 2 ^ j) := by
  refine below (form_halt j d h h3 _ u rfl ?_)
  rw [hu, ← count (W := W) (fair_two rfl rfl) 0 j (d + 1) β]; rfl

/-- The share of endless runs right is 3/10, with an error of the same kind. -/
theorem share_run (j d β : Nat) (h : d + 2 ≤ j) (h3 : 3 ≤ j) (u : Int)
    (hu : u = 10 * (S (2 ^ j) (fun t => ind 1 (W.advs j (.run (d + 1), t + β)).1) : Int) - 3 * 2 ^ j) :
    2 ^ (d + 1) * (u * u) ≤ 20 * ((2 : Int) ^ j * 2 ^ j) := by
  refine below (form_run j d h h3 _ u rfl ?_)
  rw [hu, ← count (W := W) (fair_two rfl rfl) 1 j (d + 1) β]; rfl

/-- The three endings are all there is. -/
theorem total (j : Nat) : ∀ d, d + 3 ≤ j → W.cnt 0 j (.run d) + W.cnt 1 j (.run d) + W.cnt 2 j (.run d) = 2 ^ j
  | 0, h | 1, h | 2, h => by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    have := base j; omega
  | d + 3, h => by
    have h₀ := total j d (by omega)
    have h₁ := total j (d + 1) (by omega)
    have := cnt_rec 0 (j := j) (d := d) (by omega)
    have := cnt_rec 1 (j := j) (d := d) (by omega)
    have := cnt_rec 2 (j := j) (d := d) (by omega)
    omega

theorem fate (e j d c : Nat) (h : (W.advs j (.run d, c)).1 = .fin e) : G e (enc (.A 1 c d)) := by
  have := follow G_pre step j d c
  revert h this
  generalize W.advs j (.run d, c) = x
  obtain ⟨d, n⟩ := x
  rintro rfl h
  exact h

theorem positive (j : Nat) : ∀ d, d + 6 ≤ j → 0 < W.cnt 0 j (.run (d + 3)) ∧ 0 < W.cnt 1 j (.run (d + 3)) ∧
    0 < W.cnt 2 j (.run (d + 3))
  | 0, h | 1, h => by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    have := base j
    have : 0 < 2 ^ (j + 3) := Nat.pow_pos (by decide)
    refine ⟨?_, ?_, ?_⟩ <;> refine Nat.pos_of_mul_pos_left (a := 2) ?_ <;> rw [cnt_rec _ (by omega)] <;>
      simp only [Nat.zero_add, Nat.reduceAdd] <;> omega
  | d + 2, h => by
    have ih := positive j d (by omega)
    refine ⟨?_, ?_, ?_⟩ <;> refine Nat.pos_of_mul_pos_left (a := 2) ?_ <;> rw [cnt_rec _ (by omega)] <;>
      rw [show d + 2 + 1 = d + 3 by omega] <;> omega

/-- **All three endings occur for every countdown `d ≥ 3`**, for arbitrarily large `c`. -/
theorem all_ends (d β : Nat) (hd : 3 ≤ d) : (∃ c, β ≤ c ∧ Halts trans (enc (.A 1 c d))) ∧
    (∃ c, β ≤ c ∧ ∃ a, Star (enc (.A 1 c d)) (enc (.Run a))) ∧
    ∃ c, β ≤ c ∧ ∃ d', Star (enc (.A 1 c d)) (enc (.A 2 0 d')) := by
  obtain ⟨d, rfl⟩ : ∃ i, d = i + 3 := ⟨d - 3, by omega⟩
  obtain ⟨h₀, h₁, h₂⟩ := positive (d + 6) d (Nat.le_refl _)
  have F := fair_two (W := W) rfl rfl
  obtain ⟨t, -, e₀⟩ := some_start F β h₀
  obtain ⟨u, -, e₁⟩ := some_start F β h₁
  obtain ⟨v, -, e₂⟩ := some_start F β h₂
  exact ⟨⟨_, Nat.le_add_left _ _, fate 0 _ _ _ e₀⟩, ⟨_, Nat.le_add_left _ _, fate 1 _ _ _ e₁⟩,
    _, Nat.le_add_left _ _, fate 2 _ _ _ e₂⟩

end H89542.Share
