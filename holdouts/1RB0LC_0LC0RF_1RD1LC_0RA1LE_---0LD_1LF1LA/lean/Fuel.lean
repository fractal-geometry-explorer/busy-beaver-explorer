import Map
import TM.FuelRun

/-!
# The fifth budget lasts for more than 2^1476 cycles

A cycle (`cyc`) is a whole stretch of rounds: the first block is moved over in threes for twos (`drain`), and the end of
the block spends 1 or 3 pairs.  After 2553 cycles the machine is at `(1, 1, c)` with a budget `c ≥ 2^1478`, from the fourth
refill.  From then on a cycle multiplies the first block by at least 3/2, and only a budget below 3 can halt
(`TM.FuelRun`).
-/

namespace H74998

open TM

/-- `X a b c` is on the run from blank tape. -/
def On (s : Nat × Nat × Nat) : Prop := ∃ n, steps n init = some (X s.1 s.2.1 s.2.2)

theorem on_next {a b c a' b' c' : Nat} (h : On (a, b, c)) (hn : next a b c = .ok a' b' c') : On (a', b', c') := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, hm⟩ := next_ok hn
  exact ⟨_, steps_seq trans h hm⟩

theorem drain (r c : Nat) (hr : r = 1 ∨ r = 2) : ∀ i b, On (2 * i + r, b, c) → On (r, b + 3 * i, c) := by
  intro i
  induction i with
  | zero => intro b h; simpa using h
  | succ i ih =>
    intro b h
    have h₁ : On (2 * i + r, b + 3, c) := by
      refine on_next h ?_
      rcases hr with rfl | rfl
      · cases i with
        | zero => rfl
        | succ i => rw [show 2 * (i + 1 + 1) + 1 = (2 * i + 1) + 4 by omega]; rfl
      · rw [show 2 * (i + 1) + 2 = 2 * i + 4 by omega]; rfl
    have h₂ := ih _ h₁
    rw [show b + 3 + 3 * i = b + 3 * (i + 1) by omega] at h₂
    exact h₂

/-- One cycle, `none` where the map halts or leaves its shapes. -/
def cyc (s : Nat × Nat × Nat) : Option (Nat × Nat × Nat) :=
  let r := if s.1 % 2 = 1 then 1 else 2
  if r ≤ s.1 then
    match next r (s.2.1 + 3 * ((s.1 - r) / 2)) s.2.2 with
    | .ok a b c => some (a, b, c)
    | _ => none
  else none

theorem on_cyc {s s' : Nat × Nat × Nat} (h : On s) (hc : cyc s = some s') : On s' := by
  obtain ⟨a, b, c⟩ := s
  simp only [cyc] at hc
  generalize hr : (if a % 2 = 1 then 1 else 2) = r at hc
  have hr' : (r = 1 ∨ r = 2) ∧ (r ≤ a → 2 * ((a - r) / 2) + r = a) := by split at hr <;> omega
  by_cases hle : r ≤ a
  · rw [ite_eq_left hle] at hc
    have h₁ := drain r c hr'.1 ((a - r) / 2) b (by rw [hr'.2 hle]; exact h)
    cases hn : next r (b + 3 * ((a - r) / 2)) c with
    | ok a' b' c' => rw [hn] at hc; cases hc; exact on_next h₁ hn
    | halt => rw [hn] at hc; cases hc
    | stuck => rw [hn] at hc; cases hc
  · rw [ite_eq_right hle] at hc; cases hc

def cycs : Nat → Nat × Nat × Nat → Option (Nat × Nat × Nat)
  | 0, s => some s
  | n + 1, s => match cyc s with
    | some s' => cycs n s'
    | none => none

theorem on_cycs : ∀ n s s', On s → cycs n s = some s' → On s' := by
  intro n
  induction n with
  | zero => intro s s' h hc; cases hc; exact h
  | succ n ih =>
    intro s s' h hc
    simp only [cycs] at hc
    split at hc
    · next h₁ => exact ih _ _ (on_cyc h h₁) hc
    · cases hc

/-- The states of a cycle start after a refill: the second block is 4, and a block is at least 1 long. -/
def Mid (s : Nat × Nat × Nat) : Prop := On s ∧ 1 ≤ s.1 ∧ s.2.1 = 4

theorem mid_step (s : Nat × Nat × Nat) (h : Mid s) (hf : 3 ≤ s.2.2) :
    ∃ s', Mid s' ∧ s.2.2 ≤ s'.2.2 + 3 ∧ 3 * s.1 ≤ 2 * s'.1 := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨h, ha, rfl⟩ := h
  simp only at ha hf
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 3 := ⟨c - 3, by omega⟩
  rcases (by omega : a % 2 = 1 ∨ a % 2 = 0) with hp | hp
  · obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i + 1 := ⟨a / 2, by omega⟩
    have h₁ := on_next (drain 1 _ (.inl rfl) i 4 h) (a' := 3 * i + 5) (b' := 4) (c' := c + 2)
      (by rw [show 4 + 3 * i = 3 * i + 1 + 3 by omega]; rfl)
    exact ⟨_, ⟨h₁, by simp only; omega, rfl⟩, by simp only; omega, by simp only; omega⟩
  · obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i + 2 := ⟨a / 2 - 1, by omega⟩
    have h₁ := on_next (drain 2 _ (.inr rfl) i 4 h) (a' := 4 + 3 * i + 6) (b' := 4) (c' := c) rfl
    exact ⟨_, ⟨h₁, by simp only; omega, rfl⟩, by simp only; omega, by simp only; omega⟩

theorem mid_time (s : Nat × Nat × Nat) (h : Mid s) : ∃ c, steps s.1 init = some c := by
  obtain ⟨⟨n, hn⟩, ha, -⟩ := h
  refine FuelRun.time_right hn (i := s.1) ?_
  obtain ⟨a, ha'⟩ : ∃ a, s.1 = a + 1 := ⟨s.1 - 1, by omega⟩
  show (X s.1 s.2.1 s.2.2).r (s.1 + 1) = true
  rw [ha']
  exact PairBlocks.rep_one _ (a + 1) a (by omega)

/-- What the run of cycles has to show: a full second block of 4 and a budget above `2^1478`. -/
def good : Option (Nat × Nat × Nat) → Bool
  | some (a, b, c) => decide (1 ≤ a) && decide (b = 4) && decide (2 ^ 1478 ≤ c)
  | none => false

theorem good_2553 : good (cycs 2553 (1, 1, 4)) = true := by decide +kernel

/-- **No halt in the first `2^(2^1475)` steps** (kernel). -/
theorem no_halt_fuel : ∃ c, steps (2 ^ (2 ^ 1475)) init = some c := by
  have hg := good_2553
  cases hc : cycs 2553 (1, 1, 4) with
  | none => rw [hc] at hg; cases hg
  | some s =>
    obtain ⟨a, b, c⟩ := s
    rw [hc] at hg
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hg
    have hs : Mid (a, b, c) := ⟨on_cycs _ _ _ ⟨138, init_X⟩ hc, h₁, h₂⟩
    exact FuelRun.burn_steps (tr := trans) (q₀ := St.A) (R := Mid) (size := fun s => s.1) (fuel := fun s => s.2.2)
      (d := 3) (p := 3) (q := 2) (a := 7) (b := 12) mid_step mid_time (by decide) (by decide) hs h₁
      _ (2 ^ 1478 / 36) (Nat.le_trans (by decide +kernel) h₃) (by decide +kernel)

#print axioms no_halt_fuel

end H74998
