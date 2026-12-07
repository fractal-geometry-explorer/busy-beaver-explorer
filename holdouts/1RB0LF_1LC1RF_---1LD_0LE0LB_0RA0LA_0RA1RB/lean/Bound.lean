import Orbit

/-!
# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: from a visit to a step bound

After n steps from the blank tape every cell n + 1 or more away from the head is blank (`small_steps`): a step
writes one cell and moves one cell.  A left-end visit `visit ks` has a 1 at `lastOne ks` cells right of the head
(the last cell of the last digit), so it is reached after at least `lastOne ks` steps.  With `orbitFrom` this turns
the reset map into a bound: no halt in the first `lastOne` steps (`no_halt_of_orbit`).
-/

namespace H140963

open TM

def Small (m : Nat) (c : Config) : Prop := ∀ k, m ≤ k → c.l k = false ∧ c.r k = false

theorem small_step {m : Nat} {c c' : Config} (hm : 1 ≤ m) (h : Small m c) (hs : step c = some c') :
    Small (m + 1) c' := by
  obtain ⟨l, r, s⟩ := c
  unfold step TM.step at hs
  split at hs
  · cases hs
  · rename_i w s' _
    cases hs
    intro k hk
    match k with
    | 0 => omega
    | k + 1 => exact ⟨(h k (by omega)).1, (h (k + 2) (by omega)).2⟩
  · rename_i w s' _
    cases hs
    intro k hk
    match k with
    | 0 => omega
    | 1 => omega
    | k + 2 => exact ⟨(h (k + 3) (by omega)).1, (h (k + 1) (by omega)).2⟩

theorem small_steps : ∀ (n m : Nat) (c c' : Config), 1 ≤ m → Small m c → steps n c = some c' → Small (m + n) c'
  | 0, m, c, c', _, h, hs => by cases hs; exact h
  | n + 1, m, c, c', hm, h, hs => by
    cases e : step c with
    | none => simp [steps, TM.steps, e] at hs
    | some d =>
      have hs' : steps n d = some c' := by simpa [steps, TM.steps, e] using hs
      have := small_steps n (m + 1) d c' (by omega) (small_step hm h e) hs'
      rwa [show m + 1 + n = m + (n + 1) by omega] at this

/-- Cells of the digit `k + 1` (`0 0 1 1 (0 1 1)^k`). -/
def digLen (k : Nat) : Nat := 4 + 3 * k

def digsLen : List Nat → Nat
  | [] => 0
  | k :: ks => digLen k + digsLen ks

theorem rep_last : ∀ (k : Nat) (t : Tape), rep (k + 1) [false, true, true] t (3 * k + 2) = true
  | 0, _ => rfl
  | k + 1, t => by
    show app [false, true, true] (rep (k + 1) [false, true, true] t) (3 * k + 2 + 3) = true
    exact rep_last k t

theorem dig_last (k : Nat) (t : Tape) : dig k t (digLen k - 1) = true := by
  match k with
  | 0 => rfl
  | k + 1 =>
    rw [show digLen (k + 1) - 1 = 3 * k + 2 + 4 by unfold digLen; omega]
    exact rep_last k t

theorem dig_shift (k : Nat) (t : Tape) (j : Nat) : dig k t (digLen k + j) = t j := by
  unfold dig digLen
  rw [show 4 + 3 * k + j = 3 * k + j + 4 by omega]
  show rep k [false, true, true] t (3 * k + j) = t j
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) + j = 3 * k + j + 3 by omega]
    show app [false, true, true] (rep k [false, true, true] t) (3 * k + j + 3) = t j
    exact ih

theorem digs_last : ∀ (ks : List Nat) (t : Tape), ks ≠ [] → digs ks t (digsLen ks - 1) = true
  | [], _, h => absurd rfl h
  | [k], t, _ => by
    show dig k t (digLen k + 0 - 1) = true
    exact dig_last k t
  | k :: k' :: ks, t, _ => by
    show dig k (digs (k' :: ks) t) (digLen k + digsLen (k' :: ks) - 1) = true
    have hp : 1 ≤ digsLen (k' :: ks) := by show 1 ≤ digLen k' + digsLen ks; unfold digLen; omega
    rw [show digLen k + digsLen (k' :: ks) - 1 = digLen k + (digsLen (k' :: ks) - 1) by omega, dig_shift]
    exact digs_last (k' :: ks) t (by simp)

/-- The cell of the last 1 of a visit, counted from the head. -/
def lastOne (ks : List Nat) : Nat := 5 + digsLen ks

theorem visit_last (ks : List Nat) (h : ks ≠ []) : (visit ks).r (lastOne ks) = true := by
  have e : lastOne ks = (digsLen ks - 1) + 6 := by
    have : 1 ≤ digsLen ks := by
      cases ks with
      | nil => exact absurd rfl h
      | cons k ks => show 1 ≤ digLen k + digsLen ks; unfold digLen; omega
    unfold lastOne; omega
  rw [e]
  exact digs_last ks blank h

/-- A visit reached from the blank tape takes at least `lastOne ks` steps. -/
theorem steps_ge_of_visit (n : Nat) (ks : List Nat) (h : ks ≠ []) (hs : steps n init = some (visit ks)) :
    lastOne ks ≤ n := by
  have hsm : Small 1 init := fun k _ => ⟨rfl, rfl⟩
  have := small_steps n 1 init _ (Nat.le_refl 1) hsm hs
  refine Nat.le_of_not_lt (fun hc => ?_)
  have h' : 1 + n ≤ lastOne ks := by omega
  have h2 := (this (lastOne ks) h').2
  rw [visit_last ks h] at h2
  exact absurd h2 (by decide)

/-- `digsLen` on runs. -/
def digsLenRL : List (Nat × Nat) → Nat
  | [] => 0
  | (v, n) :: l => n * digLen v + digsLenRL l

theorem digsLen_append : ∀ (a b : List Nat), digsLen (a ++ b) = digsLen a + digsLen b
  | [], _ => by simp [digsLen]
  | k :: a, b => by simp only [List.cons_append, digsLen, digsLen_append a b]; omega

theorem digsLen_rep (v : Nat) : ∀ n, digsLen (List.replicate n v) = n * digLen v
  | 0 => by simp [digsLen]
  | n + 1 => by rw [List.replicate_succ]; simp only [digsLen, digsLen_rep v n]; rw [Nat.succ_mul]; omega

theorem digsLenRL_ex : ∀ l : List (Nat × Nat), digsLen (ex l) = digsLenRL l
  | [] => rfl
  | (v, n) :: l => by simp only [ex, digsLenRL, digsLen_append, digsLen_rep, digsLenRL_ex l]

/-- **No halt before the visit `orbitFrom` reaches**: if the orbit function answers, the machine runs at least
`5 + digsLenRL ks` steps from the blank tape without halting. -/
theorem no_halt_of_orbit (f N : Nat) (ks : List (Nat × Nat)) (h : orbitFrom f N = some ks) (hk : ex ks ≠ []) :
    ∃ c, steps (5 + digsLenRL ks) init = some c := by
  obtain ⟨n, hn⟩ := orbitFrom_sound f N ks h
  have hge := steps_ge_of_visit n (ex ks) hk hn
  unfold lastOne at hge
  rw [digsLenRL_ex] at hge
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
  rw [hd] at hn
  exact steps_le trans hn

end H140963
