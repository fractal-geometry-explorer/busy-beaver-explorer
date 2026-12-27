import Phases

/-!
# 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD: the phase map with step counts

One round `Q (a+1) (m+2) (c+3) -> Q a (m+4) (c+1)` takes exactly `6m + 20` steps (`pc_round`), so a phase of `j`
rounds `Q (R+j) (m+2) (c+2j+1) -> Q R (m+2+2j) (c+1)` takes exactly `roundsT m j = 6mj + 6j(j-1) + 20j` steps
(`q_rounds_eq`).  `cost p` is that count for a phase of rounds and 0 for the other phases, so it is a lower bound for
every phase (`next_cost`).  `runC` follows the phase map and adds up the costs; `runC_sound` turns its total into a run
of the machine of at least that many steps, and `reachesT k T` (a `Bool`, for `native_decide`) says that `k` phases
from `PS 0 2`, reached from blank tape in 4 steps (`init_ps`), total at least `T`.
-/

namespace H149707

open TM

/-- One round, with its step count. -/
theorem q_round_eq (a m c : Nat) : steps (6 * m + 20) (Q (a + 1) (m + 2) (c + 3)) = some (Q a (m + 4) (c + 1)) :=
  steps_eq_of (pc_round a c m) (cfg_eq (by tape_eq) (by tape_eq)) (cfg_eq (by tape_eq) (by tape_eq))

/-- The steps of `j` rounds from `Q _ (m+2) _`. -/
def roundsT (m j : Nat) : Nat := 6 * m * j + 6 * j * (j - 1) + 20 * j

theorem roundsT_succ (m j : Nat) : roundsT m (j + 1) = (6 * m + 20) + roundsT (m + 2) j := by
  unfold roundsT
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

/-- `j` rounds, with their step count. -/
theorem q_rounds_eq (j : Nat) : ∀ R m c,
    steps (roundsT m j) (Q (R + j) (m + 2) (c + 2 * j + 1)) = some (Q R (m + 2 + 2 * j) (c + 1)) := by
  induction j with
  | zero => intro R m c; rfl
  | succ j ih =>
    intro R m c
    have h1 := q_round_eq (R + j) m (c + 2 * j)
    have h2 := ih R (m + 2) c
    rw [show R + j + 1 = R + (j + 1) by omega, show c + 2 * j + 3 = c + 2 * (j + 1) + 1 by omega] at h1
    rw [show m + 2 + 2 = m + 4 by omega, show m + 4 + 2 * j = m + 2 + 2 * (j + 1) by omega] at h2
    rw [roundsT_succ]
    exact steps_seq trans h1 h2

/-- A lower bound for the steps of one phase. -/
def cost : Ph → Nat
  | .q (R + 1) (m + 2) (c + 3) => roundsT m (min (R + 1) ((c + 2) / 2))
  | _ => 0

theorem next_cost (p p' : Ph) (h : next p = some p') : ∃ n, cost p ≤ n ∧ steps n p.cfg = some p'.cfg := by
  rcases p with ⟨a, c⟩ | ⟨R, m, c⟩ <;>
    try (obtain ⟨n, -, h⟩ := next_sound _ _ h; exact ⟨n, Nat.zero_le _, h⟩)
  rcases R with _ | R <;> rcases m with _ | _ | m <;> rcases c with _ | _ | _ | c <;>
    try (obtain ⟨n, -, h⟩ := next_sound _ _ h; exact ⟨n, Nat.zero_le _, h⟩)
  simp only [next, Option.some.injEq] at h; subst h
  have hj1 : min (R + 1) ((c + 2) / 2) ≤ R + 1 := Nat.min_le_left _ _
  have hj2 : 2 * min (R + 1) ((c + 2) / 2) ≤ c + 2 := by
    have := Nat.min_le_right (R + 1) ((c + 2) / 2); omega
  have h := q_rounds_eq (min (R + 1) ((c + 2) / 2)) (R + 1 - min (R + 1) ((c + 2) / 2)) m
    (c + 2 - 2 * min (R + 1) ((c + 2) / 2))
  refine ⟨_, Nat.le_refl _, steps_eq_of h ?_ ?_⟩
  · simp only [Ph.cfg]; congr 1 <;> omega
  · simp only [Ph.cfg]; congr 1 <;> omega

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

theorem runs_of_runC {k T : Nat} {p : Ph} (h : runC k (.ps 0 2) 0 = some (p, T)) :
    ∀ s, s ≤ T → ∃ c, steps s init = some c := by
  obtain ⟨n, hn, hs⟩ := runC_sound k _ 0 p T h
  intro s hs'
  have h2 := steps_seq trans init_ps hs
  obtain ⟨d, e⟩ : ∃ d, 4 + n = s + d := ⟨4 + n - s, by omega⟩
  rw [e] at h2
  exact steps_le trans h2

/-- `runC k` from the start is defined and totals at least `T`. -/
def reachesT (k T : Nat) : Bool :=
  match runC k (.ps 0 2) 0 with
  | some (_, T') => decide (T ≤ T')
  | none => false

theorem runs_of_reachesT {k T : Nat} (h : reachesT k T = true) : ∀ s, s ≤ T → ∃ c, steps s init = some c := by
  unfold reachesT at h
  split at h
  · next p T' hr => intro s hs; exact runs_of_runC hr s (by simp at h; omega)
  · cases h

end H149707
