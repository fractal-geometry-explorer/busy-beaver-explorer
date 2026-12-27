import Map
import TM.FuelRun

/-!
# The fifth budget lasts for more than 2^399945 phases

A phase (`cyc`) is a whole stretch of rounds: the first block is moved over in threes for twos (`drain`), and the end of
the block spends two pairs.  After 683,748 phases (`native_decide`, seconds) the machine is in the fifth budget, which
holds `c ≥ 2^399946` pairs.  From then on a phase multiplies the first block by at least 3/2, and only a budget below 3
can halt (`TM.FuelRun`).
-/

namespace H20053

open TM

/-- `X a b c k` is on the run from blank tape. -/
def On (s : Nat × Nat × Nat × Nat) : Prop := ∃ n, steps n init = some (X s.1 s.2.1 s.2.2.1 s.2.2.2)

theorem on_next {a b c k a' b' c' k' : Nat} (h : On (a, b, c, k)) (hn : next a b c k = .ok a' b' c' k') :
    On (a', b', c', k') := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, -, hm⟩ := next_ok hn
  exact ⟨_, steps_seq trans h hm⟩

theorem drain (r c k : Nat) (hr : r = 0 ∨ r = 1) : ∀ i b, On (2 * i + r, b, c + 1, k) → On (r, b + 3 * i, c + 1, k) := by
  intro i
  induction i with
  | zero => intro b h; simpa using h
  | succ i ih =>
    intro b h
    have h₁ : On (2 * i + r, b + 3, c + 1, k) := by
      refine on_next h ?_
      rcases hr with rfl | rfl
      · cases i with
        | zero => rfl
        | succ i => rw [show 2 * (i + 1 + 1) + 0 = 2 * i + 4 by omega]; rfl
      · cases i with
        | zero => rfl
        | succ i => rw [show 2 * (i + 1 + 1) + 1 = (2 * i + 1) + 4 by omega]; rfl
    have h₂ := ih _ h₁
    rw [show b + 3 + 3 * i = b + 3 * (i + 1) by omega] at h₂
    exact h₂

/-- One phase, `none` where the map halts or leaves its shapes. -/
def cyc (s : Nat × Nat × Nat × Nat) : Option (Nat × Nat × Nat × Nat) :=
  if s.2.2.1 = 0 then none else
    match next (s.1 % 2) (s.2.1 + 3 * (s.1 / 2)) s.2.2.1 s.2.2.2 with
    | .ok a b c k => some (a, b, c, k)
    | _ => none

theorem on_cyc {s s' : Nat × Nat × Nat × Nat} (h : On s) (hc : cyc s = some s') : On s' := by
  obtain ⟨a, b, c, k⟩ := s
  match c with
  | 0 => simp [cyc] at hc
  | c + 1 =>
    simp only [cyc, Nat.add_one_ne_zero, ite_false] at hc
    have h₁ := drain (a % 2) c k (by omega) (a / 2) b (by rw [Nat.div_add_mod]; exact h)
    cases hn : next (a % 2) (b + 3 * (a / 2)) (c + 1) k with
    | ok a' b' c' k' => rw [hn] at hc; cases hc; exact on_next h₁ hn
    | halt => rw [hn] at hc; cases hc
    | stuck => rw [hn] at hc; cases hc

def cycs : Nat → Nat × Nat × Nat × Nat → Option (Nat × Nat × Nat × Nat)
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

/-- The states at a phase start inside a budget. -/
def Mid (s : Nat × Nat × Nat × Nat) : Prop := On s ∧ 4 ≤ s.1 ∧ s.2.1 = 7

theorem mid_step (s : Nat × Nat × Nat × Nat) (h : Mid s) (hf : 2 ≤ s.2.2.1 - 1) :
    ∃ s', Mid s' ∧ s.2.2.1 - 1 ≤ s'.2.2.1 - 1 + 2 ∧ 3 * (s.1 - 1) ≤ 2 * (s'.1 - 1) := by
  obtain ⟨a, b, c, k⟩ := s
  obtain ⟨h, ha, rfl⟩ := h
  simp only at ha hf
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 3 := ⟨c - 3, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, a / 2 = i + 2 := ⟨a / 2 - 2, by omega⟩
  have hd := drain (a % 2) (c + 2) k (by omega) (a / 2) 7 (by rw [Nat.div_add_mod]; exact h)
  rw [show 7 + 3 * (a / 2) = 3 * i + 1 + 12 by omega] at hd
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with hp | hp
  · rw [hp] at hd
    exact ⟨_, ⟨on_next hd (a' := 3 * i + 1 + 11) (b' := 7) (c' := c + 1) (k' := k) rfl, by simp only; omega, rfl⟩,
      by simp only; omega, by simp only; omega⟩
  · rw [hp] at hd
    exact ⟨_, ⟨on_next hd (a' := 3 * i + 1 + 12) (b' := 7) (c' := c + 1) (k' := k) rfl, by simp only; omega, rfl⟩,
      by simp only; omega, by simp only; omega⟩

theorem mid_time (s : Nat × Nat × Nat × Nat) (h : Mid s) : ∃ c, steps (s.1 - 1) init = some c := by
  obtain ⟨⟨n, hn⟩, ha, -⟩ := h
  refine FuelRun.time_right hn (i := s.1 - 1) ?_
  exact PairBlocks.rep_one _ s.1 (s.1 - 1) (by omega)

/-- What the run of phases has to show: a phase start with a budget of at least `2^399946` pairs. -/
def good : Option (Nat × Nat × Nat × Nat) → Bool
  | some (a, b, c, _) => decide (4 ≤ a) && decide (b = 7) && decide (2 ^ 399946 + 1 ≤ c)
  | none => false

theorem good_683748 : good (cycs 683748 (15, 7, 7, 1)) = true := by native_decide

/-- **No halt in the first `2^(2^399944)` steps** (`native_decide` for the first 683,748 phases, kernel for the rest). -/
theorem no_halt_fuel : ∃ c, steps (2 ^ (2 ^ 399944)) init = some c := by
  have hg := good_683748
  cases hc : cycs 683748 (15, 7, 7, 1) with
  | none => rw [hc] at hg; cases hg
  | some s =>
    obtain ⟨a, b, c, k⟩ := s
    rw [hc] at hg
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hg
    have hs : Mid (a, b, c, k) := ⟨on_cycs _ _ _ ⟨1188, init_X⟩ hc, h₁, h₂⟩
    exact FuelRun.burn_steps (tr := trans) (q₀ := St.A) (R := Mid) (size := fun s => s.1 - 1)
      (fuel := fun s => s.2.2.1 - 1) (d := 2) (p := 3) (q := 2) (a := 7) (b := 12) mid_step mid_time (by decide)
      (by decide) hs (Nat.le_sub_of_add_le (Nat.le_trans (by decide) h₁))
      _ (2 ^ 399946 / 25) (Nat.le_trans (by decide +kernel) (Nat.le_sub_of_add_le h₃)) (by decide +kernel)

#print axioms no_halt_fuel

end H20053
