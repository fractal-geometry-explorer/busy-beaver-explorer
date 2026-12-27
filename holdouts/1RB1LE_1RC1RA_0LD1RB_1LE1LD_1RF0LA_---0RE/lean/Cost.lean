import Phases

/-!
# 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE: the phase map with step counts

One bounce over `k` words of `10` takes exactly `4k + 10` steps (`pc_round`), so a phase of `b` bounces
`PQ (m+b) k (t+2b+1) -> PQ m (k + 2 * b) (t+1)` takes exactly `bounceT k b = 4 * k * b + 4 * b * (b - 1) + 10 * b` steps (`q_rounds_eq`).
`cost p` is that count for a phase of bounces and 0 for the other phases, so it is a lower bound for every phase
(`next_cost`).  `runC` follows the phase map and adds up the costs; `runC_sound` turns its total into a run of the
machine of at least that many steps, and `reachesT k T` (a `Bool`, for `native_decide`) says that `k` phases from
`PR 0 2`, reached from blank tape in 2 steps (`init_r`) total at least `T`.
-/

namespace H137865

open TM

/-- One bounce, with its step count. -/
theorem q_round_eq (m k t : Nat) : steps (4 * k + 10) (PQ (m + 1) k (t + 3)) = some (PQ m (k + 2) (t + 1)) :=
  steps_eq_of (pc_round k m t) (cfg_eq (by tape_eq) (by tape_eq)) (cfg_eq (by tape_eq) (by tape_eq))

/-- The steps of `b` bounces from `k` words. -/
def bounceT (k b : Nat) : Nat := 4 * k * b + 4 * b * (b - 1) + 10 * b

theorem bounceT_succ (k b : Nat) : bounceT k (b + 1) = (4 * k + 10) + bounceT (k + 2) b := by
  unfold bounceT
  cases b with
  | zero => simp
  | succ b =>
    simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

/-- `b` bounces, with their step count. -/
theorem q_rounds_eq (b : Nat) : ∀ m k t, steps (bounceT k b) (PQ (m + b) k (t + 2 * b + 1)) = some (PQ m (k + 2 * b) (t + 1)) := by
  induction b with
  | zero => intro m k t; rfl
  | succ b ih =>
    intro m k t
    have h1 := q_round_eq (m + b) k (t + 2 * b)
    have h2 := ih m (k + 2) t
    rw [show m + b + 1 = m + (b + 1) by omega, show t + 2 * b + 3 = t + 2 * (b + 1) + 1 by omega] at h1
    rw [show k + 2 + 2 * b = k + 2 * (b + 1) by omega] at h2
    rw [bounceT_succ]
    exact steps_seq trans h1 h2

/-- A lower bound for the steps of one phase. -/
def cost : Ph → Nat
  | .q (m + 1) k (t + 3) => bounceT k (min (m + 1) ((t + 2) / 2))
  | _ => 0

theorem next_cost (p p' : Ph) (h : next p = some p') : ∃ n, cost p ≤ n ∧ steps n p.cfg = some p'.cfg := by
  rcases p with ⟨x, z⟩ | ⟨x, y⟩ | ⟨m, k, t⟩ <;>
    try (obtain ⟨n, -, h⟩ := next_sound _ _ h; exact ⟨n, Nat.zero_le _, h⟩)
  rcases m with _ | m <;> rcases t with _ | _ | _ | t <;>
    try (obtain ⟨n, -, h⟩ := next_sound _ _ h; exact ⟨n, Nat.zero_le _, h⟩)
  simp only [next, Option.some.injEq] at h; subst h
  have hk1 : min (m + 1) ((t + 2) / 2) ≤ m + 1 := Nat.min_le_left _ _
  have hk2 : 2 * min (m + 1) ((t + 2) / 2) ≤ t + 2 := by
    have := Nat.min_le_right (m + 1) ((t + 2) / 2); omega
  have h := q_rounds_eq (min (m + 1) ((t + 2) / 2)) (m + 1 - min (m + 1) ((t + 2) / 2)) k
    (t + 2 - 2 * min (m + 1) ((t + 2) / 2))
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

theorem runs_of_runC {k T : Nat} {p : Ph} (h : runC k (.r 0 2) 0 = some (p, T)) :
    ∀ s, s ≤ T → ∃ c, steps s init = some c := by
  obtain ⟨n, hn, hs⟩ := runC_sound k _ 0 p T h
  intro s hs'
  have h2 := steps_seq trans init_r hs
  obtain ⟨d, e⟩ : ∃ d, 2 + n = s + d := ⟨2 + n - s, by omega⟩
  rw [e] at h2
  exact steps_le trans h2

/-- `runC k` from the start is defined and totals at least `T`. -/
def reachesT (k T : Nat) : Bool :=
  match runC k (.r 0 2) 0 with
  | some (_, T') => decide (T ≤ T')
  | none => false

theorem runs_of_reachesT {k T : Nat} (h : reachesT k T = true) : ∀ s, s ≤ T → ∃ c, steps s init = some c := by
  unfold reachesT at h
  split at h
  · next p T' hr => intro s hs; exact runs_of_runC hr s (by simp at h; omega)
  · cases h

end H137865
