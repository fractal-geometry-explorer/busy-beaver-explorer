import Far
import TM.FallWalk

/-!
# Many rounds of the walk at once

A round from tail `Q h k` to the next tail `Q` reads one binary digit of `k`: a *push* turns `2 q + r` into `q + a`, a *continue* followed
by its `P` round into `5 q + a`.  Which of the two comes depends on `h` and on the companion, which starts again as `1 0 (10)^3` at every
push.  The segment is about `4 k` long after a push and loses 4 at a tick, so a lower bound for its length is enough.  That is a walk of
`TM/FallWalk.lean`.
-/

set_option autoImplicit false

namespace H98520.Jump

open TM TM.MixedWalk TM.FallWalk

/-- What a round needs to know besides `k`: the segment has at least `L + 1` ones, the companion is `a.b`, the tail `Q h k`. -/
structure J where
  L : Nat
  a : Nat
  b : Nat
  h : Bool

/-- A push leaves a segment of more than `cap` ones. -/
abbrev cap : Nat := 2 ^ 30

/-- `comp` without the segment's second number. -/
def cmp (L a b : Nat) : Option (Nat × Nat × Nat) :=
  match a with
  | 0 => if 4 ≤ L then some (L - 4, 2 * b - 4, 2) else none
  | 1 => none
  | 2 => if 4 ≤ L then some (L - 4, 2 * b - 2, 3) else none
  | 3 => none
  | a + 4 => some (L, a, b + 2)

def nxt (s : J) (r : Nat) : Option (J × Int) :=
  match cmp s.L s.a s.b with
  | none => none
  | some (L, a, b) =>
    if s.h = (kind s.a != 2) then
      let d := 5 * r + if kind s.a = 0 then 11 else 9
      match cmp L a b with
      | none => none
      | some (L', a', b') =>
        match kind a with
        | 0 => some (⟨L', a', b', d % 2 == 1⟩, ((d - 2) / 2 : Nat))
        | 1 => some (⟨L', a', b', d % 2 == 0⟩, ((d - 3) / 2 : Nat))
        | _ => some (⟨L', a', b', d % 2 == 0⟩, ((d - 1) / 2 : Nat))
    else
      match kind s.a with
      | 2 => some (⟨cap, 0, 3, r % 2 == 1⟩, -2)
      | _ => some (⟨cap, 0, 3, r % 2 == 0⟩, if r = 0 then -3 else -2)

def W : Walk J where
  bits _ := 1
  mul s := if s.h = (kind s.a != 2) then 5 else 1
  nxt := nxt
  need _ := cap

/-- The machine comes from `c` to a tape with this segment, companion and tail `Q h k`, in `k²` steps or more. -/
def P (c : Config) (s : J) (k : Nat) : Prop :=
  ∃ X y T t, Good ⟨X, y, s.a, s.b, .Q s.h k⟩ ∧ s.L ≤ X ∧ k * k ≤ t ∧ steps t c = some (R (S.tape ⟨X, y, s.a, s.b, .Q s.h k⟩ T))

theorem cmp_comp {L X y a b L' a' b' : Nat} (hL : L ≤ X) (h : cmp L a b = some (L', a', b')) :
    ∃ X' y', comp X y a b = some (X', y', a', b') ∧ L' ≤ X' := by
  unfold cmp at h
  split at h
  · split at h
    · cases h; exact ⟨X - 4, y + 2, by simp only [comp]; exact ite_eq_left (by omega), by omega⟩
    · cases h
  · cases h
  · split at h
    · cases h; exact ⟨X - 4, y + 2, by simp only [comp]; exact ite_eq_left (by omega), by omega⟩
    · cases h
  · cases h
  · cases h; exact ⟨X, y, rfl, hL⟩

theorem kind3 (a : Nat) : kind a = 0 ∨ kind a = 1 ∨ kind a = 2 := by unfold kind; split <;> (try split) <;> simp

theorem rule (c : Config) : FallWalk.Rule W (P c) := by
  intro s q r s' a hr hn hx hP
  obtain ⟨X, y, T, t, g, hL, -, ht⟩ := hP
  obtain ⟨L, a₀, b₀, h⟩ := s
  simp only [W, Nat.pow_one] at hr hn hx hL ht g ⊢
  unfold nxt at hx
  simp only at hx
  split at hx
  · cases hx
  next L₁ a₁ b₁ e₁ =>
  obtain ⟨X₁, y₁, c₁, hL₁⟩ := cmp_comp (y := y) hL e₁
  have hk : ¬ 2 * q + r < 5 := by simp only [cap] at hn; omega
  split at hx
  · next hh =>
    rw [ite_eq_left hh]
    split at hx
    · cases hx
    next L₂ a₂ b₂ e₂ =>
    obtain ⟨X₂, y₂, c₂, hL₂⟩ := cmp_comp (y := y₁) hL₁ e₂
    have n₁ : next ⟨X, y, a₀, b₀, .Q h (2 * q + r)⟩ = some ⟨X₁, y₁, a₁, b₁, .P (5 * (2 * q + r) + if kind a₀ = 0 then 11 else 9)⟩ := by
      simp only [next, c₁]
      rw [ite_eq_left hh, ite_eq_right (by omega)]
    obtain ⟨o₁, g₁⟩ := next_ok g n₁
    obtain ⟨T₁, t₁, -, -, h₁⟩ := o₁ T
    generalize hd : (if kind a₀ = 0 then 11 else 9) = d at *
    have hd' : d = 11 ∨ d = 9 := by rw [← hd]; split <;> simp
    -- the second round
    have fin : ∀ (h' : Bool) (k' : Nat), next ⟨X₁, y₁, a₁, b₁, .P (5 * (2 * q + r) + d)⟩ = some ⟨X₂, y₂, a₂, b₂, .Q h' k'⟩ →
        P c ⟨L₂, a₂, b₂, h'⟩ k' := by
      intro h' k' n₂
      obtain ⟨o₂, g₂⟩ := next_ok g₁ n₂
      obtain ⟨T₂, t₂, -, l₂, h₂⟩ := o₂ T₁
      exact ⟨X₂, y₂, T₂, t + t₁ + t₂, g₂, hL₂, Nat.le_trans l₂ (Nat.le_add_left _ _), steps_seq trans (steps_seq trans ht h₁) h₂⟩
    have par : ∀ x, ((5 * (2 * q + r) + d) % 2 == x) = ((5 * r + d) % 2 == x) := by
      intro x; congr 1; omega
    have c3 : ¬ 5 * (2 * q + r) + d < 3 := by omega
    rcases kind3 a₁ with e | e | e
    · rw [e] at hx; cases hx
      exact ⟨(5 * (2 * q + r) + d - 2) / 2, fin _ _ (by simp only [next, c₂]; rw [ite_eq_right c3, e]; simp only [par]), by push_cast; omega⟩
    · rw [e] at hx; cases hx
      exact ⟨(5 * (2 * q + r) + d - 3) / 2, fin _ _ (by simp only [next, c₂]; rw [ite_eq_right c3, e]; simp only [par]), by push_cast; omega⟩
    · rw [e] at hx; cases hx
      exact ⟨(5 * (2 * q + r) + d - 1) / 2, fin _ _ (by simp only [next, c₂]; rw [ite_eq_right c3, e]; simp only [par]), by push_cast; omega⟩
  · next hh =>
    rw [ite_eq_right hh]
    have fin : ∀ (X' : Nat) (h' : Bool) (k' : Nat), cap ≤ X' → next ⟨X, y, a₀, b₀, .Q h (2 * q + r)⟩ = some ⟨X', 8, 0, 3, .Q h' k'⟩ →
        P c ⟨cap, 0, 3, h'⟩ k' := by
      intro X' h' k' hX n₁
      obtain ⟨o₁, g₁⟩ := next_ok g n₁
      obtain ⟨T₁, t₁, -, l₁, h₁⟩ := o₁ T
      exact ⟨X', 8, T₁, t + t₁, g₁, hX, Nat.le_trans l₁ (Nat.le_add_left _ _), steps_seq trans ht h₁⟩
    have par : ∀ x, ((2 * q + r) % 2 == x) = (r % 2 == x) := by intro x; congr 1; omega
    have hk4 : ¬ 2 * q + r < 4 := by omega
    have hr2 : r = 0 ∨ r = 1 := by omega
    simp only [cap] at hn fin hx
    rcases kind3 a₀ with e | e | e
    · rw [e] at hx; cases hx
      refine ⟨(2 * q + r - 5) / 2, fin (4 * (2 * q + r) - 8) _ _ (by omega) (by simp only [next, c₁]; rw [ite_eq_right hh, e]; simp only [par]; rw [ite_eq_right hk]), ?_⟩
      rcases hr2 with rfl | rfl <;> simp <;> omega
    · rw [e] at hx; cases hx
      refine ⟨(2 * q + r - 5) / 2, fin (4 * (2 * q + r) - 10) _ _ (by omega) (by simp only [next, c₁]; rw [ite_eq_right hh, e]; simp only [par]; rw [ite_eq_right hk]), ?_⟩
      rcases hr2 with rfl | rfl <;> simp <;> omega
    · rw [e] at hx; cases hx
      refine ⟨(2 * q + r - 4) / 2, fin (4 * (2 * q + r) - 6) _ _ (by omega) (by simp only [next, c₁]; rw [ite_eq_right hh, e]; simp only [par]; rw [ite_eq_right hk4]), ?_⟩
      omega

theorem mul_pos (s : J) : 0 < W.mul s := by simp only [W]; split <;> decide

/-- `m` rounds one by one from `s`, then jumps until the number has more than `B` binary digits, and at least `10^e` is reached. -/
def far (e B m f : Nat) (s : S) : Bool := match iter (m + 1) s with
  | some ⟨X, _, a, b, .Q h k⟩ => match FallWalk.run W B f ⟨min X cap, a, b, h⟩ k with
    | some (_, k') => decide (10 ^ e ≤ k')
    | none => false
  | _ => false

theorem far_runs {s : S} (g : Good s) (T : Tape) {t₀ e E B m f : Nat} {c : Config} (hs : steps t₀ c = some (R (s.tape T)))
    (hE : E = e + e) (h : far e B m f s = true) : ∃ d, steps (10 ^ E) c = some d := by
  subst hE
  unfold far at h
  split at h
  case h_2 => cases h
  next X y a b h' k e0 =>
  split at h
  case h_2 => cases h
  next s' k' hw =>
  have ho := iter_orbit (m + 1) 0 s s _ rfl e0
  rw [Nat.zero_add] at ho
  obtain ⟨gu, -⟩ := orbit_reach g T _ _ ho
  obtain ⟨T', t, hl, hr⟩ := orbit_lo g T m _ ho
  obtain ⟨⟨X', y', T'', t', -, -, hk, hd⟩, -⟩ := run_sound mul_pos (rule c) B f _ _ _ _ hw
    ⟨X, y, T', t₀ + t, gu, Nat.min_le_left _ _, Nat.le_trans hl (Nat.le_add_left _ _), steps_seq trans hs hr⟩
  have h2 := of_decide_eq_true h
  have h3 := Nat.mul_le_mul h2 h2
  rw [← Nat.pow_add] at h3
  rw [show t' = 10 ^ (e + e) + (t' - 10 ^ (e + e)) by omega] at hd
  exact steps_le trans hd

/-! ## The three holdouts with this table -/

/-- 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC. -/
theorem far_sound {e E B m f : Nat} (hE : E = e + e) (h : far e B m f sA = true) : ∃ c, steps (10 ^ E) init = some c :=
  far_runs goodA _ startA hE h

/-- 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA. -/
theorem far_sound1 {e E B m f : Nat} (hE : E = e + e) (h : far e B m f sE = true) : ∃ c, TM.steps sib1 (10 ^ E) (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := far_runs goodE _ startE hE h
  have h := steps_rename (δ' := sib1) ren1 (by intro q b; cases q <;> cases b <;> rfl) (10 ^ E) (blankCfg .E)
  rw [hc] at h; exact ⟨_, h⟩

/-- 1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB. -/
theorem far_sound2 {e E B m f : Nat} (hE : E = e + e) (h : far e B m f sD = true) : ∃ c, TM.steps sib2 (10 ^ E) (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := far_runs goodD _ startD hE h
  have h := steps_rename (δ' := sib2) ren2 (by intro q b; cases q <;> cases b <;> rfl) (10 ^ E) (blankCfg .D)
  rw [hc] at h; exact ⟨_, h⟩

end H98520.Jump

#print axioms H98520.Jump.far_sound
