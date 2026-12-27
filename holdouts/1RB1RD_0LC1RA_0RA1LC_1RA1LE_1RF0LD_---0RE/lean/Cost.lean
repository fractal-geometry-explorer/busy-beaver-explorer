import Phases

/-!
# 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE: the phase map with step counts

A phase of bounces `PQ (m+k) j (t+2k+1) -> PQ m (j+k) (t+1)` takes exactly `8jk + 4k(k-1) + 10k` steps (`q_rounds_eq`,
from `pc_round`: one bounce over `j` words takes `8j + 10`).  `cost p` is that count for a phase of bounces and 0 for
the other phases, so it is a lower bound for every phase (`next_cost`).  `runC` follows the phase map and adds up the
costs; `runC_sound` turns its total into a run of the machine of at least that many steps.
-/

namespace H113619

open TM

/-- One bounce, with its step count. -/
theorem q_round_eq (m j t : Nat) : steps (8 * j + 10) (PQ (m + 1) j (t + 3)) = some (PQ m (j + 1) (t + 1)) :=
  steps_eq_of (pc_round j m t) (cfg_eq (by tape_eq) (by tape_eq)) (cfg_eq (by tape_eq) (by tape_eq))

/-- The steps of `k` bounces from `j` words. -/
def bounceT (j k : Nat) : Nat := 8 * j * k + 4 * k * (k - 1) + 10 * k

theorem bounceT_succ (j k : Nat) : bounceT j (k + 1) = (8 * j + 10) + bounceT (j + 1) k := by
  unfold bounceT
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc,
      Nat.mul_comm k j]
    omega

/-- `k` bounces, with their step count. -/
theorem q_rounds_eq (k : Nat) : ∀ m j t, steps (bounceT j k) (PQ (m + k) j (t + 2 * k + 1)) = some (PQ m (j + k) (t + 1)) := by
  induction k with
  | zero => intro m j t; rfl
  | succ k ih =>
    intro m j t
    have h1 := q_round_eq (m + k) j (t + 2 * k)
    have h2 := ih m (j + 1) t
    rw [show m + k + 1 = m + (k + 1) by omega, show t + 2 * k + 3 = t + 2 * (k + 1) + 1 by omega] at h1
    rw [show j + 1 + k = j + (k + 1) by omega] at h2
    rw [bounceT_succ]
    exact steps_seq trans h1 h2

/-- A lower bound for the steps of one phase. -/
def cost : Ph → Nat
  | .q (m + 1) j (t + 3) => bounceT j (min (m + 1) ((t + 2) / 2))
  | _ => 0

theorem next_cost (p p' : Ph) (h : next p = some p') : ∃ n, cost p ≤ n ∧ steps n p.cfg = some p'.cfg := by
  match p, h with
  | .q (m + 1) j (t + 3), h =>
    simp only [next, Option.some.injEq] at h; subst h
    have hk1 : min (m + 1) ((t + 2) / 2) ≤ m + 1 := Nat.min_le_left _ _
    have hk2 : 2 * min (m + 1) ((t + 2) / 2) ≤ t + 2 := by
      have := Nat.min_le_right (m + 1) ((t + 2) / 2); omega
    have h := q_rounds_eq (min (m + 1) ((t + 2) / 2)) (m + 1 - min (m + 1) ((t + 2) / 2)) j
      (t + 2 - 2 * min (m + 1) ((t + 2) / 2))
    refine ⟨_, Nat.le_refl _, steps_eq_of h ?_ ?_⟩
    · simp only [Ph.cfg]; congr 1 <;> omega
    · simp only [Ph.cfg]; congr 1; omega
  | .e x z, h => obtain ⟨n, -, h⟩ := next_sound _ _ h; exact ⟨n, Nat.zero_le _, h⟩
  | .a x y, h => obtain ⟨n, -, h⟩ := next_sound _ _ h; exact ⟨n, Nat.zero_le _, h⟩
  | .q 0 j t, h => obtain ⟨n, -, h⟩ := next_sound _ _ h; exact ⟨n, Nat.zero_le _, h⟩
  | .q (m + 1) j 0, h => obtain ⟨n, -, h⟩ := next_sound _ _ h; exact ⟨n, Nat.zero_le _, h⟩
  | .q (m + 1) j 1, h => obtain ⟨n, -, h⟩ := next_sound _ _ h; exact ⟨n, Nat.zero_le _, h⟩
  | .q (m + 1) j 2, h => obtain ⟨n, -, h⟩ := next_sound _ _ h; exact ⟨n, Nat.zero_le _, h⟩

/-- `k` phases from `p`, adding up the costs to `T`. -/
def runC : Nat → Ph → Nat → Option (Ph × Nat)
  | 0, p, T => some (p, T)
  | k + 1, p, T => match next p with
    | none => none
    | some q => runC k q (T + cost p)

theorem runC_sound : ∀ k p T p' T', runC k p T = some (p', T') → ∃ n, T + n ≥ T' ∧ steps n p.cfg = some p'.cfg
  | 0, p, T, p', T', h => by
    simp only [runC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨0, by omega, rfl⟩
  | k + 1, p, T, p', T', h => by
    simp only [runC] at h
    cases hp : next p with
    | none => rw [hp] at h; cases h
    | some q =>
      rw [hp] at h
      obtain ⟨n1, hn1, h1⟩ := next_cost p q hp
      obtain ⟨n2, hn2, h2⟩ := runC_sound k q _ p' T' h
      exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩

/-- If `runC k` from blank tape totals `T`, the machine runs `T` steps without halting. -/
theorem runs_of_runC {k T : Nat} {p : Ph} (h : runC k (.a 0 0) 0 = some (p, T)) :
    ∀ s, s ≤ T → ∃ c, steps s init = some c := by
  obtain ⟨n, hn, hs⟩ := runC_sound k _ 0 p T h
  intro s hs'
  obtain ⟨d, e⟩ : ∃ d, n = s + d := ⟨n - s, by omega⟩
  rw [e, ← init_pa] at hs
  exact steps_le trans hs

/-- `runC k` from blank tape is defined and totals at least `T`. -/
def reachesT (k T : Nat) : Bool :=
  match runC k (.a 0 0) 0 with
  | some (_, T') => decide (T ≤ T')
  | none => false

theorem runs_of_reachesT {k T : Nat} (h : reachesT k T = true) : ∀ s, s ≤ T → ∃ c, steps s init = some c := by
  unfold reachesT at h
  split at h
  · next p T' hr => intro s hs; exact runs_of_runC hr s (by simp at h; omega)
  · cases h

end H113619
