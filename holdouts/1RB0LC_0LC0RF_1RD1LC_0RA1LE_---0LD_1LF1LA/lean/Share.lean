import Map
import TM.FairShare

/-!
# How a budget ends: as many halts as refills

With `c` pairs left an even first block costs 3 pairs and an odd one 1 (`next`, Map.lean).  When no pair is left the machine goes
on until the first block is even, and then the parity of the second block decides: a refill or a halt.  The parities are
exact coin flips over any `2^j` values in a row (`TM.FairShare`).  So after any number of rounds exactly as many starts
have halted as have refilled the budget (`share`), and the undecided starts are at most `2^(c + 2)` of `2^j`
(`undecided`): the share of each ending tends to exactly 1/2.
-/

namespace H74998.Share

open TM FairShare

/-- Supply 0: the first block is 2, no pair is left, and the second block decides.  Supply 1: no pair, second block 3.
Supply `c + 2`: `c` pairs, second block 4. -/
def W : Walk where
  q := 2
  p := 3
  A := fun f r => if r = 0 then (if f = 1 then 3 else 4) else (if f = 1 then 3 else if f = 2 then 4 else if f = 3 then 8 else 9)
  out := fun f r => match f, r with
    | 0, 0 => .fin 1
    | 0, _ => .fin 0
    | 1, 0 => .run 1
    | 1, _ => .run 0
    | 2, 0 => .run 1
    | 2, _ => .run 0
    | 3, 0 => .run 2
    | 3, _ => .run 1
    | 4, 0 => .run 3
    | 4, _ => .run 1
    | f + 5, 0 => .run (f + 4)
    | f + 5, _ => .run (f + 2)
  hq := by decide

def C : Nat → Nat → Config
  | 0, b => X 2 b 0
  | 1, n => X (n + 1) 3 0
  | c + 2, n => X (n + 1) 4 c

/-- Ending 0: the machine halts.  Ending 1: the budget is refilled. -/
def G : Nat → Config → Prop
  | 0, c => Halts trans c
  | _, c => ∃ k, Star trans c (X 1 1 (k + 1))

theorem G_pre (e : Nat) (c c' : Config) (h : Star trans c c') (h' : G e c') : G e c := by
  match e with
  | 0 => exact Halts.pre h h'
  | e + 1 => obtain ⟨z, h'⟩ := h'; exact ⟨z, h.trans h'⟩

theorem go {a b c a' b' c' : Nat} (h : next a b c = .ok a' b' c') : Star trans (X a b c) (X a' b' c') :=
  let ⟨n, hn⟩ := next_ok h; ⟨n + 1, hn⟩

theorem drain (r c : Nat) (hr : r = 1 ∨ r = 2) : ∀ i b, Star trans (X (2 * i + r) b c) (X r (b + 3 * i) c)
  | 0, b => by rw [show 2 * 0 + r = r by omega]; exact Star.refl _
  | i + 1, b => by
    refine (go (a' := 2 * i + r) (b' := b + 3) (c' := c) ?_).trans ?_
    · rcases hr with rfl | rfl
      · cases i with
        | zero => rfl
        | succ i => rw [show 2 * (i + 1 + 1) + 1 = (2 * i + 1) + 4 by omega]; rfl
      · rw [show 2 * (i + 1) + 2 = 2 * i + 4 by omega]; rfl
    · rw [show b + 3 * (i + 1) = b + 3 + 3 * i by omega]; exact drain r c hr i (b + 3)

/-- An odd first block `2 i + 1`. -/
theorem odd {i b c a' b' c' : Nat} (h : next 1 (b + 3 * i) c = .ok a' b' c') :
    Star trans (X (2 * i + 1) b c) (X a' b' c') := (drain 1 c (.inl rfl) i b).trans (go h)

theorem even {i b c a' b' c' : Nat} (h : next 2 (b + 3 * i) c = .ok a' b' c') :
    Star trans (X (2 * i + 1 + 1) b c) (X a' b' c') := (drain 2 c (.inr rfl) i b).trans (go h)

theorem step (f n : Nat) : Does trans C G (C f n) (W.adv (.run f, n)) := by
  obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i ∨ n = 2 * i + 1 := ⟨n / 2, by omega⟩
  · rcases f with _ | _ | _ | _ | _ | f <;>
      simp only [Walk.adv, W, Does, C, G, Nat.mul_mod_right, show 2 * i / 2 = i by omega]
    · exact ⟨i, go (by simp [next])⟩
    · exact odd (by rw [show 3 + 3 * i = 3 * i + 3 by omega]; rfl)
    · exact odd (by rw [show 4 + 3 * i = 3 * i + 1 + 3 by omega]; rfl)
    · exact odd (by rw [show 4 + 3 * i = 3 * i + 1 + 3 by omega]; rfl)
    · exact odd (by rw [show 4 + 3 * i = 3 * i + 1 + 3 by omega]; rfl)
    · exact odd (by rw [show 4 + 3 * i = 3 * i + 1 + 3 by omega]; rfl)
  · rcases f with _ | _ | _ | _ | _ | f <;>
      simp only [Walk.adv, W, Does, C, G, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
    · exact next_halt (by simp [next])
    · show Star trans _ (X 2 (3 * i + 3) 0)
      rw [show 3 * i + 3 = 3 + 3 * i by omega]; exact drain 2 0 (.inr rfl) i 3
    · show Star trans _ (X 2 (3 * i + 4) 0)
      rw [show 3 * i + 4 = 4 + 3 * i by omega]; exact drain 2 0 (.inr rfl) i 4
    · refine even (a' := 3 * i + 8 + 1) ?_
      exact (by rw [show 3 * i + 8 + 1 = 4 + 3 * i + 5 by omega]; rfl)
    · refine even (a' := 3 * i + 9 + 1) ?_
      exact (by rw [show 3 * i + 9 + 1 = 4 + 3 * i + 6 by omega]; rfl)
    · refine even (a' := 3 * i + 9 + 1) ?_
      exact (by rw [show 3 * i + 9 + 1 = 4 + 3 * i + 6 by omega]; rfl)

theorem row (e j f : Nat) : W.cnt e (j + 1) (.run f) = W.cnt e j (W.out f 0) + W.cnt e j (W.out f 1) := by
  show 0 + _ + _ = _; rw [Nat.zero_add]

theorem cnt_fin (e e' j : Nat) : W.cnt e j (.fin e') = if e' = e then 2 ^ j else 0 := by cases j <;> rfl

/-- As many halts as refills. -/
theorem cnt_eq : ∀ j f, W.cnt 0 j (.run f) = W.cnt 1 j (.run f)
  | 0, _ => rfl
  | j + 1, 0 => by
    rw [row, row]; show W.cnt 0 j (.fin 1) + W.cnt 0 j (.fin 0) = W.cnt 1 j (.fin 1) + W.cnt 1 j (.fin 0)
    simp [cnt_fin]
  | j + 1, 1 | j + 1, 2 => by rw [row, row]; exact congr (congrArg _ (cnt_eq j 1)) (cnt_eq j 0)
  | j + 1, 3 => by rw [row, row]; exact congr (congrArg _ (cnt_eq j 2)) (cnt_eq j 1)
  | j + 1, 4 => by rw [row, row]; exact congr (congrArg _ (cnt_eq j 3)) (cnt_eq j 1)
  | j + 1, f + 5 => by rw [row, row]; exact congr (congrArg _ (cnt_eq j (f + 4))) (cnt_eq j (f + 2))

theorem cnt_zero (j : Nat) : 2 * W.cnt 0 (j + 1) (.run 0) = 2 ^ (j + 1) := by
  rw [row, show W.cnt 0 j (W.out 0 0) = 0 from cnt_fin 0 1 j, show W.cnt 0 j (W.out 0 1) = 2 ^ j from cnt_fin 0 0 j,
    Nat.pow_succ]; omega

theorem cnt_le : ∀ j f, 2 * W.cnt 0 j (.run f) ≤ 2 ^ j ∧ 2 ^ j ≤ 2 * W.cnt 0 j (.run f) + 2 ^ f
  | 0, f => by
    have : 0 < 2 ^ f := Nat.pow_pos (by decide)
    show 0 ≤ 1 ∧ 1 ≤ 0 + 2 ^ f; omega
  | j + 1, 0 => by rw [cnt_zero]; omega
  | 1, 1 | 1, 2 => by
    show 0 ≤ 2 ∧ 2 ≤ 0 + _; omega
  | j + 2, 1 | j + 2, 2 => by
    rw [row]
    have h₀ := cnt_zero j
    have h₁ := cnt_le (j + 1) 1
    simp only [Nat.pow_succ, Nat.pow_zero] at *
    refine ⟨?_, ?_⟩ <;> simp only [W] at * <;> omega
  | j + 1, 3 => by
    have h : W.cnt 0 (j + 1) (.run 3) = W.cnt 0 j (.run 2) + W.cnt 0 j (.run 1) := row 0 j 3
    have h₁ := cnt_le j 1
    have h₂ := cnt_le j 2
    rw [h, Nat.pow_succ]; omega
  | j + 1, 4 => by
    have h : W.cnt 0 (j + 1) (.run 4) = W.cnt 0 j (.run 3) + W.cnt 0 j (.run 1) := row 0 j 4
    have h₁ := cnt_le j 1
    have h₂ := cnt_le j 3
    rw [h, Nat.pow_succ]; omega
  | j + 1, f + 5 => by
    have h : W.cnt 0 (j + 1) (.run (f + 5)) = W.cnt 0 j (.run (f + 4)) + W.cnt 0 j (.run (f + 2)) := row 0 j (f + 5)
    have h₁ := cnt_le j (f + 4)
    have h₂ := cnt_le j (f + 2)
    simp only [Nat.pow_succ] at *; omega

/-- **As many halts as refills**, after any number `j` of rounds: among any `2^j` first blocks in a row. -/
theorem share (j c β : Nat) : S (2 ^ j) (fun t => ind 0 (W.advs j (.run (c + 2), t + β)).1) =
    S (2 ^ j) (fun t => ind 1 (W.advs j (.run (c + 2), t + β)).1) := by
  have h := fun e => count (W := W) (fair_two rfl rfl) e j (c + 2) β
  exact (h 0).trans ((cnt_eq j (c + 2)).trans (h 1).symm)

/-- **At most `2^(c + 2)` of the `2^j` starts are undecided**, so the share of halts tends to 1/2. -/
theorem undecided (j c β : Nat) : 2 * S (2 ^ j) (fun t => ind 0 (W.advs j (.run (c + 2), t + β)).1) ≤ 2 ^ j ∧
    2 ^ j ≤ 2 * S (2 ^ j) (fun t => ind 0 (W.advs j (.run (c + 2), t + β)).1) + 2 ^ (c + 2) := by
  have h := count (W := W) (fair_two rfl rfl) 0 j (c + 2) β
  have h' := cnt_le j (c + 2)
  rw [← h] at h'; exact h'

theorem fate (e j f n : Nat) (h : (W.advs j (.run f, n)).1 = .fin e) : G e (C f n) := by
  have := follow G_pre step j f n
  revert h this
  generalize W.advs j (.run f, n) = x
  obtain ⟨d, n⟩ := x
  rintro rfl h
  exact h

/-- **Both endings occur for every budget `c`**, for arbitrarily large first blocks. -/
theorem both_ends (c β : Nat) : (∃ a, β ≤ a ∧ Halts trans (X a 4 c)) ∧
    ∃ a, β ≤ a ∧ ∃ k, Star trans (X a 4 c) (X 1 1 (k + 1)) := by
  have h := (cnt_le (c + 3) (c + 2)).2
  have hp : 0 < 2 ^ (c + 2) := Nat.pow_pos (by decide)
  rw [Nat.pow_succ 2 (c + 2)] at h
  obtain ⟨t, -, h₁⟩ := some_start (W := W) (fair_two rfl rfl) (e := 0) (k := c + 3) (f := c + 2) β (by omega)
  obtain ⟨u, -, h₂⟩ := some_start (W := W) (fair_two rfl rfl) (e := 1) (k := c + 3) (f := c + 2) β
    (by rw [← cnt_eq]; omega)
  exact ⟨⟨t + β + 1, by omega, fate 0 _ _ _ h₁⟩, u + β + 1, by omega, fate 1 _ _ _ h₂⟩

end H74998.Share
