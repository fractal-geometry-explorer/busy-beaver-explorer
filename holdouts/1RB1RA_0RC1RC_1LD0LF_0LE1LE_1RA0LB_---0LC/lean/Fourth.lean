import Epoch
import TM.ResidueWalk
import TM.DigitRun

/-!
# The fourth epoch outlasts its count

From blank tape the epochs of the game start at `X(4, 5)`, `X(4, 57)` and `X(4, 210273201)`.  The third one is evaluated here in Lean, by
`TM/ResidueWalk.lean`: with `y = n/2 + 4` a round is `y ↦ ⌈3y/2⌉`, and the count `m` loses 1 or 2.  The fourth starts at `X(4, m)` with a
number `m` of 82,000,544 binary digits.

`grow`: an epoch cannot stop before `m` is used up, and a round uses at most 2 of it, while `n` grows by a half or more.  So the fourth epoch
makes at least `m / 2` rounds, and by then there is a 1 on the tape further out than cell `2^(m/4)`: the machine makes more than
`2^(2^82000000)` steps without halting (`no_halt_of_above`; `FourthRun.lean` has the evaluation).
-/

set_option autoImplicit false

namespace H24009

open TM DM

/-- The run from blank tape comes to `X(n, m)`, `s = (n, m)`. -/
def Rch (s : Nat × Nat) : Prop := ∃ t c, steps t init = some c ∧ XRel s c

theorem Rch.game {s s' : Nat × Nat} (h : Rch s) (e : game s = some s') : Rch s' := by
  obtain ⟨t, c, ht, hx⟩ := h
  have := game_step s c hx
  rw [e] at this
  obtain ⟨c', ⟨n, hn⟩, hx'⟩ := this
  exact ⟨_, c', steps_seq trans ht hn, hx'⟩

theorem Rch.start : Rch (4, 5) := by
  obtain ⟨n, hn⟩ := (nx (s := .D7 0 0) rfl)
  exact ⟨12 + (n + 1), _, steps_seq trans blank_start hn, by decide, by decide, rfl⟩

/-- Rounds up to the start of the next epoch. -/
def play : Nat → Nat × Nat → Option Nat
  | 0, _ => none
  | f + 1, s => match game s with
    | none => none
    | some s' => if s'.1 = 4 then some s'.2 else play f s'

theorem play_sound : ∀ (f : Nat) (s : Nat × Nat) (m : Nat), play f s = some m → Rch s → Rch (4, m) := by
  intro f
  induction f with
  | zero => intro s m h; cases h
  | succ f ih =>
    intro s m h hr
    unfold play at h
    split at h
    · cases h
    · next s' e =>
      split at h
      · next h4 =>
        cases h
        have := hr.game e
        rwa [show s' = (4, s'.2) from Prod.ext h4 rfl] at this
      · exact ih _ _ h (hr.game e)

/-! ## Many rounds at once -/

/-- The rounds with `m ≥ 2`, on `y = n/2 + 4` and the count `m`. -/
def W : ResidueWalk.Walk where
  q := 2
  p := 3
  A r := if r = 0 then 0 else 2
  g r c := if 2 ≤ c then some (if r = 0 then c - 1 else c - 2) else none
  hq := by decide

theorem go_sound : ∀ (k y c y' c' : Nat), ResidueWalk.go W k y c = some (y', c') → 6 ≤ y → Rch (2 * y - 8, c) → 6 ≤ y' ∧ Rch (2 * y' - 8, c') := by
  intro k
  induction k with
  | zero => intro y c y' c' h h6 hr; cases h; exact ⟨h6, hr⟩
  | succ k ih =>
    intro y c y' c' h h6 hr
    simp only [ResidueWalk.go, ResidueWalk.Walk.nxt, W] at h
    split at h
    · next y₁ c₁ h₁ =>
      split at h₁
      · next c₂ h₂ =>
        split at h₂
        · next hc =>
          cases h₁
          obtain ⟨c₀, rfl⟩ : ∃ c₀, c = c₀ + 2 := ⟨c - 2, by omega⟩
          refine ih _ _ _ _ h (by split <;> omega) (hr.game ?_)
          cases h₂
          simp only [game]
          split
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; congr 2 <;> omega
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 2 <;> omega
        · cases h₂
      · cases h₁
    · cases h

/-- Rounds in blocks of `16 · 2^t`, as long as the count is large enough for the next block. -/
def walk : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, y, c => some (y, c)
  | f + 1, y, c => if c < 40 then some (y, c) else
    match ResidueWalk.fast W (ResidueWalk.powers W ((c - 2) / 32).log2).1 y c with
    | some (y, c) => walk f y c
    | none => none

theorem walk_sound : ∀ (f y c y' c' : Nat), walk f y c = some (y', c') → 6 ≤ y → Rch (2 * y - 8, c) → 6 ≤ y' ∧ Rch (2 * y' - 8, c') := by
  intro f
  induction f with
  | zero => intro y c y' c' h h6 hr; cases h; exact ⟨h6, hr⟩
  | succ f ih =>
    intro y c y' c' h h6 hr
    unfold walk at h
    split at h
    · cases h; exact ⟨h6, hr⟩
    · split at h
      · next y₁ c₁ h₁ =>
        obtain ⟨h7, hr'⟩ := go_sound _ _ _ _ _ (ResidueWalk.fast_sound W _ (ResidueWalk.powers_good W _).1 _ _ _ _ h₁) h6 hr
        exact ih _ _ _ _ h h7 hr'
      · cases h

/-- From an epoch `X(4, m)` to the next one. -/
def epoch (m : Nat) : Option Nat := match walk 200 6 m with
  | some (y, c) => play 100 (2 * y - 8, c)
  | none => none

theorem epoch_sound {m m' : Nat} (h : epoch m = some m') (hr : Rch (4, m)) : Rch (4, m') := by
  unfold epoch at h
  split at h
  · next y c e => exact play_sound _ _ _ h (walk_sound _ _ _ _ _ e (Nat.le_refl _) hr).2
  · cases h

/-! ## An epoch lasts as long as its count -/

theorem round {n m : Nat} (hm : 3 ≤ m) (hr : Rch (n, m)) : ∃ n' m', m ≤ m' + 2 ∧ 3 * n ≤ 2 * n' ∧ Rch (n', m') := by
  obtain ⟨_, _, _, h2, h4, _⟩ := id hr
  simp only at h2 h4
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  by_cases h : n % 4 = 0
  · exact ⟨3 * n / 2 + 4, m + 1, by omega, by omega, hr.game (by simp only [game]; exact ite_eq_left h)⟩
  · exact ⟨(3 * n + 10) / 2, m, by omega, by omega, hr.game (by simp only [game]; exact ite_eq_right h)⟩

theorem grow : ∀ (t n m : Nat), 4 * t + 1 ≤ m → Rch (n, m) → ∃ n' m', 1 ≤ m' ∧ 2 ^ t * n ≤ n' ∧ Rch (n', m') := by
  intro t
  induction t with
  | zero => intro n m hm hr; exact ⟨n, m, by omega, by omega, hr⟩
  | succ t ih =>
    -- two rounds double `n`
    intro n m hm hr
    obtain ⟨n₁, m₁, a₁, b₁, r₁⟩ := round (by omega) hr
    obtain ⟨n₂, m₂, a₂, b₂, r₂⟩ := round (by omega) r₁
    obtain ⟨n', m', a, b, r⟩ := ih n₂ m₂ (by omega) r₂
    refine ⟨n', m', a, Nat.le_trans ?_ b, r⟩
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

theorem rep_zeros (c : Nat) (T : Tape) : rep c [false, false] (cons true T) (2 * c) = true := by
  induction c with
  | zero => rfl
  | succ c ih => exact ih

/-- There is a 1 in cell `n + 1` or `n` to the right of the head at `X(n, m)`. -/
theorem cell {n m : Nat} {c : Config} (hm : 1 ≤ m) (h : XRel (n, m) c) : c.r (2 * ((n - 4) / 2) + 5) = true := by
  obtain ⟨_, _, rfl⟩ := h
  match m with
  | 1 => exact rep_zeros _ _
  | m + 2 =>
    simp only [E]
    split <;> exact rep_zeros _ _

/-- **From an epoch that starts with a count above `2^(k+3)` on, the machine makes at least `2^(2^k)` steps without halting.** -/
theorem no_halt_of_epoch {m k : Nat} (hr : Rch (4, m)) (hm : 2 ^ (k + 3) ≤ m) : ∃ c, steps (2 ^ 2 ^ k) init = some c := by
  have h0 : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have h1 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
  obtain ⟨n, m', hm', hn, t, c, ht, hx⟩ := grow (2 ^ k) 4 m (by omega) hr
  have hc := cell hm' hx
  obtain ⟨h2, h4, _⟩ := id hx
  simp only at h2 h4
  exact DigitRun.runs_of_cell trans ht (.inr hc) _ (by omega)

/-- The epoch from `X(4, m)` ends with a new count of `2^e` or more. -/
def above (m e : Nat) : Bool := match epoch m with
  | some m' => decide (2 ^ e ≤ m')
  | none => false

theorem no_halt_of_above {m k e : Nat} (hr : Rch (4, m)) (he : e = k + 3) (h : above m e = true) : ∃ c, steps (2 ^ 2 ^ k) init = some c := by
  subst he
  unfold above at h
  split at h
  · next m' hm => exact no_halt_of_epoch (epoch_sound hm hr) (of_decide_eq_true h)
  · cases h

/-- The third epoch starts at `X(4, 210273201)`. -/
theorem third : Rch (4, 210273201) :=
  play_sound 100 (4, 57) _ (by decide +kernel) (play_sound 100 (4, 5) _ (by decide +kernel) Rch.start)

end H24009

#print axioms H24009.no_halt_of_above
#print axioms H24009.third
