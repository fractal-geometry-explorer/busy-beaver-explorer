import Reset
import TM.FairShare

/-!
# How a phase ends: a halt for exactly one start in four

A step takes 2 off the countdown `c` (`next`, Reset.lean).  At the end the machine halts if `x` is even and the block it is
turned into is even too; after `c = 1` with the tail `1^6` one more short phase comes first.  The parities are exact
coin flips over any `2^j` values of `x` in a row (`TM.FairShare`), so exactly a quarter of the starts halt (`share`), and both
endings occur for every countdown (`both_ends`).
-/

namespace H130861.Share

open TM FairShare

/-- Supply 0, 1: the last block, before a halt.  Supply 2: the short phase.  Supply `3 + 2 c`: countdown `c`, tail `1^3`; supply
`4 + 2 c`: countdown `c`, tail `1^6`. -/
def W : Walk where
  q := 2
  p := 3
  A := fun f r => if f = 2 then 11 + r else if f = 3 then 7 else if f = 4 then 10 else if f = 5 then 4 else
    if f = 6 then 4 + r else 8 + r
  out := fun f r => match f, r with
    | 0, 0 | 1, 0 => .fin 0
    | 0, _ | 1, _ => .fin 1
    | 2, _ => .run 5
    | 3, 0 | 4, 0 => .run 0
    | 5, 0 => .run 1
    | 3, _ | 4, _ | 5, _ => .fin 1
    | 6, _ => .run 2
    | f + 7, _ => .run (f + 3)
  hq := by decide

def C : Nat → Nat → Config
  | 0, n => K 4 (n + 6) T2
  | 1, n => K 4 (n + 6) T13
  | 2, n => H130861.W (n + 6) 3 R3
  | f + 3, n => Ph (n + 2) (f / 2) (f % 2 == 1)

/-- Ending 0: the machine halts.  Ending 1: a new phase starts. -/
def G : Nat → Config → Prop
  | 0, c => Halts H130861.trans c
  | _, c => ∃ x c' six, x ≤ 6 ∧ Star H130861.trans c (Ph x c' six)

theorem G_pre (e : Nat) (c c' : Config) (h : Star H130861.trans c c') (h' : G e c') : G e c := by
  match e with
  | 0 => exact Halts.pre h h'
  | e + 1 => obtain ⟨x, y, s, hx, h'⟩ := h'; exact ⟨x, y, s, hx, h.trans h'⟩

theorem of1 {c c' : Config} (h : Reaches1 c c') : Star H130861.trans c c' := let ⟨n, _, h⟩ := h; ⟨n, h⟩

theorem C_ph (c n : Nat) (six : Bool) : C (2 * c + (if six then 4 else 3)) n = Ph (n + 2) c six := by
  cases six
  · show Ph (n + 2) (2 * c / 2) (2 * c % 2 == 1) = _
    rw [show 2 * c / 2 = c by omega, show 2 * c % 2 = 0 by omega]; rfl
  · show Ph (n + 2) ((2 * c + 1) / 2) ((2 * c + 1) % 2 == 1) = _
    rw [show (2 * c + 1) / 2 = c by omega, show (2 * c + 1) % 2 = 1 by omega]; rfl

/-- An odd block at the end starts a new phase, an even one halts. -/
theorem last2 (n : Nat) : G (n % 2) (K 4 (n + 6) T2) := by
  have h := conv4_2 (n + 6) (by omega)
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with e | e <;> rw [e]
  · rw [k4T2, ite_t (by omega)] at h; exact h
  · rw [k4T2, ite_f (by omega)] at h; exact ⟨_, _, _, by omega, of1 h⟩

theorem last13 (n : Nat) : G (n % 2) (K 4 (n + 6) T13) := by
  have h := conv4_13 (n + 6) (by omega)
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with e | e <;> rw [e]
  · rw [k4T13, ite_t (by omega)] at h; exact h
  · rw [k4T13, ite_f (by omega)] at h; exact ⟨_, _, _, by omega, of1 h⟩

theorem even0 (i : Nat) (six : Bool) : Star H130861.trans (Ph (2 * i + 2) 0 six) (K 4 (3 * i + 10 + tl six) T2) := by
  have h := (wrun_even i (5 + tl six) T2).then (tend2_2 _)
  rw [ph0, show 3 * i + 10 + tl six = 5 + tl six + 3 * i + 1 + 4 by omega]; exact of1 h

theorem even1 (i : Nat) : Star H130861.trans (Ph (2 * i + 2) 1 false) (K 4 (3 * i + 10) T13) := by
  have h := (wrun_even i 5 T13).then (tend2_13 _)
  rw [ph1f, show 3 * i + 10 = 5 + 3 * i + 1 + 4 by omega]; exact of1 h

/-- An odd `x` never halts. -/
theorem odd (i c : Nat) (six : Bool) (hc : c = 0 ∨ c = 1 ∧ six = false) : G 1 (Ph (2 * i + 1 + 2) c six) := by
  have h := next_spec (2 * i + 1 + 2) c six (by omega)
  rcases hc with rfl | ⟨rfl, rfl⟩ <;> simp only [next] at h <;> rw [ite_f (by omega)] at h <;>
    simp only [k5T2, k5T13] at h <;> split at h <;> exact ⟨_, _, _, by omega, of1 h⟩

/-- The way into the short phase. -/
theorem short4 (B : Nat) (hB : 6 ≤ B) : Reaches1 (K 4 B T16) (H130861.W B 3 R3) := by
  rcases parity B with ⟨b, rfl | rfl⟩ <;> obtain ⟨b, rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
  · exact of_rule (by omega) (k4_e_T16 b) (by tq) (by tq)
  · exact of_rule (by omega) (k4_o_T16 b) (by tq) (by tq)

theorem short5 (B : Nat) (hB : 6 ≤ B) : Reaches1 (K 5 B T16) (H130861.W (B + 1) 3 R3) := by
  rcases parity B with ⟨b, rfl | rfl⟩ <;> obtain ⟨b, rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
  · exact of_rule (by omega) (k5_e_T16 b) (by tq) (by tq)
  · exact of_rule (by omega) (k5_o_T16 b) (by tq) (by tq)

theorem six_even (i : Nat) : Star H130861.trans (Ph (2 * i + 2) 1 true) (H130861.W (3 * i + 10) 3 R3) := by
  have h := of1 (((wrun_even i 5 T16).then (tend2_16 _)).trans (short4 _ (by omega)))
  rw [ph1t, show 3 * i + 10 = 5 + 3 * i + 1 + 4 by omega]; exact h

theorem six_odd (i : Nat) : Star H130861.trans (Ph (2 * i + 1 + 2) 1 true) (H130861.W (3 * i + 11) 3 R3) := by
  have h := of1 (((wrun_odd (i + 1) 5 T16).then (tend1_16 _)).trans (short5 _ (by omega)))
  rw [ph1t, show 3 * i + 11 = 5 + 3 * (i + 1) + 1 + 1 + 1 by omega]; exact h

theorem down (n c m : Nat) (six : Bool) (h : m + 2 = 3 * (n + 2) / 2 + 7) :
    Star H130861.trans (Ph (n + 2) (c + 2) six) (Ph (m + 2) c six) := by
  rw [h]; exact of1 (next_spec (n + 2) (c + 2) six (by omega))

theorem down' (f n m : Nat) (h : m + 2 = 3 * (n + 2) / 2 + 7) : Star H130861.trans (C (f + 7) n) (C (f + 3) m) := by
  show Star _ (Ph (n + 2) ((f + 4) / 2) ((f + 4) % 2 == 1)) (Ph (m + 2) (f / 2) (f % 2 == 1))
  rw [show (f + 4) / 2 = f / 2 + 2 by omega, show (f + 4) % 2 = f % 2 by omega]
  exact down n _ m _ h

theorem step (f n : Nat) : Does H130861.trans C G (C f n) (W.adv (.run f, n)) := by
  obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i ∨ n = 2 * i + 1 := ⟨n / 2, by omega⟩
  · rcases f with _ | _ | _ | _ | _ | _ | _ | f <;>
      simp only [Walk.adv, W, Does, Nat.mul_mod_right, show 2 * i / 2 = i by omega]
    · have := last2 (2 * i); rwa [Nat.mul_mod_right] at this
    · have := last13 (2 * i); rwa [Nat.mul_mod_right] at this
    · have := of1 (short (2 * i + 6) (by omega))
      rw [show 3 * (2 * i + 6) / 2 + 4 = 3 * i + 11 + 2 by omega] at this; exact this
    · exact even0 i false
    · exact even0 i true
    · exact even1 i
    · exact six_even i
    · exact down' f (2 * i) (3 * i + 8) (by omega)
  · rcases f with _ | _ | _ | _ | _ | _ | _ | f <;>
      simp only [Walk.adv, W, Does, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
    · have := last2 (2 * i + 1); rwa [show (2 * i + 1) % 2 = 1 by omega] at this
    · have := last13 (2 * i + 1); rwa [show (2 * i + 1) % 2 = 1 by omega] at this
    · have := of1 (short (2 * i + 1 + 6) (by omega))
      rw [show 3 * (2 * i + 1 + 6) / 2 + 4 = 3 * i + 12 + 2 by omega] at this; exact this
    · exact odd i 0 false (.inl rfl)
    · exact odd i 0 true (.inl rfl)
    · exact odd i 1 false (.inr ⟨rfl, rfl⟩)
    · exact six_odd i
    · exact down' f (2 * i + 1) (3 * i + 9) (by omega)

theorem row (e j f : Nat) : W.cnt e (j + 1) (.run f) = W.cnt e j (W.out f 0) + W.cnt e j (W.out f 1) := by
  show 0 + _ + _ = _; rw [Nat.zero_add]

theorem cnt_fin (e e' j : Nat) : W.cnt e j (.fin e') = if e' = e then 2 ^ j else 0 := by cases j <;> rfl

/-- Half of the last blocks halt. -/
theorem half (f : Nat) (hf : f = 0 ∨ f = 1) (j : Nat) : 2 * W.cnt 0 (j + 1) (.run f) = 2 ^ (j + 1) ∧
    2 * W.cnt 1 (j + 1) (.run f) = 2 ^ (j + 1) := by
  rw [row, row, Nat.pow_succ]
  rcases hf with rfl | rfl <;>
  · show 2 * (W.cnt 0 j (.fin 0) + W.cnt 0 j (.fin 1)) = _ ∧ 2 * (W.cnt 1 j (.fin 0) + W.cnt 1 j (.fin 1)) = _
    simp only [cnt_fin, ite_true, ite_false, Nat.zero_ne_one, Nat.one_ne_zero]; omega

/-- The rows 3, 4 and 5: an odd `x` is safe, an even one leaves a coin flip. -/
theorem quarter (f f' : Nat) (hf' : f' = 0 ∨ f' = 1) (h₀ : W.out f 0 = .run f') (h₁ : W.out f 1 = .fin 1) (j : Nat) :
    4 * W.cnt 0 (j + 2) (.run f) = 2 ^ (j + 2) ∧ 4 * W.cnt 1 (j + 2) (.run f) = 3 * 2 ^ (j + 2) := by
  have h := half f' hf' j
  rw [row, row, h₀, h₁, cnt_fin, cnt_fin, Nat.pow_succ 2 (j + 1)]
  simp only [ite_true, ite_false, Nat.one_ne_zero]; omega

theorem twice (f f' : Nat) (h₀ : W.out f 0 = .run f') (h₁ : W.out f 1 = .run f') (e j : Nat) :
    W.cnt e (j + 1) (.run f) = 2 * W.cnt e j (.run f') := by rw [row, h₀, h₁]; omega

theorem cnt_quarter : ∀ j f, f / 2 + 3 ≤ j → 4 * W.cnt 0 j (.run (f + 3)) = 2 ^ j ∧ 4 * W.cnt 1 j (.run (f + 3)) = 3 * 2 ^ j
  | j + 3, 0, _ => quarter 3 0 (.inl rfl) rfl rfl (j + 1)
  | j + 3, 1, _ => quarter 4 0 (.inl rfl) rfl rfl (j + 1)
  | j + 3, 2, _ => quarter 5 1 (.inr rfl) rfl rfl (j + 1)
  | j + 4, 3, _ => by
    have h := quarter 5 1 (.inr rfl) rfl rfl j
    rw [twice 6 2 rfl rfl, twice 6 2 rfl rfl, twice 2 5 rfl rfl, twice 2 5 rfl rfl, Nat.pow_succ 2 (j + 3), Nat.pow_succ 2 (j + 2)]
    omega
  | j + 1, f + 4, h => by
    have ih := cnt_quarter j f (by omega)
    rw [twice (f + 7) (f + 3) rfl rfl, twice (f + 7) (f + 3) rfl rfl, Nat.pow_succ]; omega

theorem fate (e j f n : Nat) (h : (W.advs j (.run f, n)).1 = .fin e) : G e (C f n) := by
  have := follow G_pre step j f n
  revert h this
  generalize W.advs j (.run f, n) = x
  obtain ⟨d, n⟩ := x
  rintro rfl h
  exact h

/-- **Exactly one in four**: of any `2^j` values of `x` in a row (`j ≥ c + 3`), a quarter halt when the countdown `c` is used up, and
three quarters start a new phase, for both tails. -/
theorem share (j c β : Nat) (six : Bool) (h : c + 3 ≤ j) :
    4 * FairShare.S (2 ^ j) (fun t => ind 0 (W.advs j (.run (2 * c + if six then 4 else 3), t + β)).1) = 2 ^ j ∧
    4 * FairShare.S (2 ^ j) (fun t => ind 1 (W.advs j (.run (2 * c + if six then 4 else 3), t + β)).1) = 3 * 2 ^ j := by
  have h₁ := fun e => count (W := W) (fair_two rfl rfl) e j (2 * c + if six then 4 else 3) β
  have h₂ := cnt_quarter j (2 * c + if six then 1 else 0) (by split <;> omega)
  rw [show 2 * c + (if six then 1 else 0) + 3 = 2 * c + if six then 4 else 3 by split <;> omega] at h₂
  exact ⟨(congrArg (4 * ·) (h₁ 0)).trans h₂.1, (congrArg (4 * ·) (h₁ 1)).trans h₂.2⟩

/-- **Both endings occur for every countdown and both tails**, for arbitrarily large `x`. -/
theorem both_ends (c β : Nat) (six : Bool) : (∃ x, β ≤ x ∧ Halts H130861.trans (Ph x c six)) ∧
    ∃ x, β ≤ x ∧ ∃ x' c' six', x' ≤ 6 ∧ Star H130861.trans (Ph x c six) (Ph x' c' six') := by
  have h := share (c + 3) c β six (Nat.le_refl _)
  have hp : 0 < 2 ^ (c + 3) := Nat.pow_pos (by decide)
  have F := fun e => count (W := W) (fair_two rfl rfl) e (c + 3) (2 * c + if six then 4 else 3) β
  have F0 : 4 * W.cnt 0 (c + 3) (.run (2 * c + if six then 4 else 3)) = 2 ^ (c + 3) :=
    (congrArg (4 * ·) (F 0)).symm.trans h.1
  have F1 : 4 * W.cnt 1 (c + 3) (.run (2 * c + if six then 4 else 3)) = 3 * 2 ^ (c + 3) :=
    (congrArg (4 * ·) (F 1)).symm.trans h.2
  obtain ⟨t, -, h₁⟩ := some_start (W := W) (fair_two rfl rfl) (e := 0) (k := c + 3) (f := 2 * c + if six then 4 else 3) β (by omega)
  obtain ⟨u, -, h₂⟩ := some_start (W := W) (fair_two rfl rfl) (e := 1) (k := c + 3)
    (f := 2 * c + if six then 4 else 3) β (by omega)
  have g₁ := fate _ _ _ _ h₁
  have g₂ := fate _ _ _ _ h₂
  rw [C_ph] at g₁ g₂
  exact ⟨⟨t + β + 2, by omega, g₁⟩, u + β + 2, by omega, g₂⟩

end H130861.Share
