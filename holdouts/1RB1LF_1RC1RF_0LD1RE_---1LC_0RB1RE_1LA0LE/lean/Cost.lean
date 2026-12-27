import Doubling

/-!
# 1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE: the node map with step counts

A round `Cs c (x+3) n (z+3) -> Cs c (x+1) (n+2) (z+2)` takes exactly `6n + 14` steps (`round` in `Rules.lean`), so
`j` rounds in a row take exactly `RT n j = 6nj + 6j(j-1) + 14j` (`rounds_eq`).  `innerC` is the sweep map `inner` of
`Map.lean` with all the rounds up to the next end, carry, merge or bracket taken at once, and with the steps of those
rounds added up (every other move counted as 0 steps, a lower bound).  `innerC_sem` and `FC_sem` say that this many
steps of the machine do happen; `runC` follows the nodes from `Tv none 2 0` (blank tape after 7 steps) and adds the
counts, and `runs_of_reachesT` turns the total into a run of the machine without a halt.
-/

namespace H21883

open TM

theorem steq_of {n : Nat} {c c' d d' : Config} (h : steps n d = some d') (e1 : c = d) (e2 : c' = d') :
    steps n c = some c' := by subst e1; subst e2; exact h

/-- One round, with its step count. -/
theorem round_eq (c : Option Nat) (x n z : Nat) :
    steps (6 * n + 14) (Cs c (x + 3) n (z + 3)) = some (Cs c (x + 1) (n + 2) (z + 2)) := by
  refine steq_of (round n (rep x [true] (Br c)) (rep z [true, false] (cons true blank))) rfl ?_
  simp only [Cs, Rgt]; rw [tt_rot]; rfl

/-- The steps of `j` rounds from `n`. -/
def RT (n j : Nat) : Nat := 6 * n * j + 6 * j * (j - 1) + 14 * j

theorem RT_succ (n j : Nat) : RT n (j + 1) = (6 * n + 14) + RT (n + 2) j := by
  unfold RT
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

theorem rounds_eq (j : Nat) : ∀ c x n z,
    steps (RT n j) (Cs c (x + 1 + 2 * j) n (z + 2 + j)) = some (Cs c (x + 1) (n + 2 * j) (z + 2)) := by
  induction j with
  | zero => intro c x n z; rfl
  | succ j ih =>
    intro c x n z
    have h1 := round_eq c (x + 2 * j) n (z + j)
    have h2 := ih c x (n + 2) z
    rw [show x + 2 * j + 1 = x + 1 + 2 * j by omega, show z + j + 2 = z + 2 + j by omega] at h1
    rw [show n + 2 + 2 * j = n + 2 * (j + 1) by omega] at h2
    rw [RT_succ, show x + 1 + 2 * (j + 1) = x + 2 * j + 3 by omega, show z + 2 + (j + 1) = z + j + 3 by omega]
    exact steps_seq trans h1 h2

/-- The sweep map with the rounds taken at once, and a lower bound for its steps. -/
def innerC : Option Nat → Nat → Nat → Nat → Option (Node × Nat)
  | some c, 3, n, z + 3 => innerC none 2 (c + n + 3) (z + 2)
  | some c, 3, n, 2 => innerC none 2 (c + n + 3) 1
  | some c, 3, n, 1 => innerC none 2 (c + n + 2) 0
  | some c, 3, n, 0 => some (.vis none 2 (c + n + 3), 0)
  | none, x + 3, n, z + 3 =>
    (innerC none (x + 3 - 2 * min ((x + 2) / 2) (z + 1)) (n + 2 * min ((x + 2) / 2) (z + 1))
      (z + 3 - min ((x + 2) / 2) (z + 1))).map (fun r => (r.1, r.2 + RT n (min ((x + 2) / 2) (z + 1))))
  | none, x + 3, n, 2 => innerC none (x + 1) (n + 2) 1
  | none, x + 3, n, 1 => innerC none (x + 1) (n + 1) 0
  | none, x + 3, n, 0 => some (.vis none (x + 1) (n + 2), 0)
  | some c, x + 4, n, z + 3 =>
    (innerC (some c) (x + 4 - 2 * min ((x + 2) / 2) (z + 1)) (n + 2 * min ((x + 2) / 2) (z + 1))
      (z + 3 - min ((x + 2) / 2) (z + 1))).map (fun r => (r.1, r.2 + RT n (min ((x + 2) / 2) (z + 1))))
  | some c, x + 4, n, 2 => innerC (some c) (x + 2) (n + 2) 1
  | some c, x + 4, n, 1 => innerC (some c) (x + 2) (n + 1) 0
  | some c, x + 4, n, 0 => some (.vis (some c) (x + 2) (n + 2), 0)
  | c, 2, n, z + 4 => innerC c (2 * n + 4) 1 (z + 2)
  | c, 2, n, 3 => innerC c (2 * n + 4) 1 1
  | c, 2, n, 2 => innerC c (2 * n + 4) 0 0
  | c, 2, n, 1 => some (.vis c (2 * n + 4) 0, 0)
  | c, 2, n, 0 => some (.vis c (2 * n + 5) 0, 0)
  | none, 1, n, z + 5 => innerC (some (n + 1)) 2 1 (z + 2)
  | none, 1, n, 4 => innerC (some (n + 1)) 2 1 1
  | none, 1, n, 3 => innerC (some (n + 1)) 2 0 0
  | none, 1, n, 2 => some (.vis (some (n + 1)) 2 0, 0)
  | none, 1, n + 1, 1 => some (.rs n, 0)
  | none, 1, 0, 1 => none
  | none, 1, n, 0 => some (.vis none (2 * n + 7) 0, 0)
  | some _, 1, _, _ => none
  | _, 0, _, _ => none
termination_by _ _ _ w => w
decreasing_by all_goals (first | omega | (rw [Nat.min_def]; split <;> omega))

/-- What `innerC` claims: the node it gives is reached in at least the steps it counts. -/
def SemC (x : Config) : Option (Node × Nat) → Prop
  | some (v, T) => ∃ n, T ≤ n ∧ steps n x = some v.cfg
  | none => True

theorem semC_of_reach {x : Config} {v : Node} (h : Reach x v.cfg) : SemC x (some (v, 0)) := by
  obtain ⟨n, h⟩ := h; exact ⟨n + 1, Nat.zero_le _, h⟩

theorem semC_pre {x y : Config} {o : Option (Node × Nat)} (h : Reach x y) (hy : SemC y o) : SemC x o := by
  match o, hy with
  | none, _ => trivial
  | some (v, T), ⟨m, hm, h2⟩ => obtain ⟨n, h1⟩ := h; exact ⟨n + 1 + m, by omega, steps_seq trans h1 h2⟩

theorem semC_rounds {c : Option Nat} {x n z j : Nat} {o : Option (Node × Nat)}
    (hy : SemC (Cs c (x + 1) (n + 2 * j) (z + 2)) o) :
    SemC (Cs c (x + 1 + 2 * j) n (z + 2 + j)) (o.map (fun r => (r.1, r.2 + RT n j))) := by
  match o, hy with
  | none, _ => trivial
  | some (v, T), ⟨m, hm, h2⟩ => exact ⟨RT n j + m, by simp only; omega, steps_seq trans (rounds_eq j c x n z) h2⟩

theorem innerC_sem (w : Nat) : ∀ c x n, SemC (Cs c x n w) (innerC c x n w) := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro c x n
    match c, x, n, w with
    | some c, 3, n, z + 3 => rw [innerC]; exact semC_pre (m_merge c n z) (ih (z + 2) (by omega) none 2 (c + n + 3))
    | some c, 3, n, 2 => rw [innerC]; exact semC_pre (m_merge_w2 c n) (ih 1 (by omega) none 2 (c + n + 3))
    | some c, 3, n, 1 => rw [innerC]; exact semC_pre (m_merge_w1 c n) (ih 0 (by omega) none 2 (c + n + 2))
    | some c, 3, n, 0 => rw [innerC]; exact semC_of_reach (v := .vis none 2 (c + n + 3)) (m_final_br c n)
    | none, x + 3, n, z + 3 =>
      rw [innerC]
      have hj1 : 2 * min ((x + 2) / 2) (z + 1) ≤ x + 2 := by
        have := Nat.min_le_left ((x + 2) / 2) (z + 1); omega
      have hj2 : min ((x + 2) / 2) (z + 1) ≤ z + 1 := Nat.min_le_right _ _
      have hr := ih (z + 3 - min ((x + 2) / 2) (z + 1)) (by
        have : 1 ≤ min ((x + 2) / 2) (z + 1) := Nat.le_min.mpr ⟨by omega, by omega⟩
        omega) none (x + 3 - 2 * min ((x + 2) / 2) (z + 1)) (n + 2 * min ((x + 2) / 2) (z + 1))
      have e1 : x + 3 - 2 * min ((x + 2) / 2) (z + 1) = (x + 2 - 2 * min ((x + 2) / 2) (z + 1)) + 1 := by omega
      have e2 : z + 3 - min ((x + 2) / 2) (z + 1) = (z + 1 - min ((x + 2) / 2) (z + 1)) + 2 := by omega
      rw [e1, e2] at hr ⊢
      have := semC_rounds (j := min ((x + 2) / 2) (z + 1)) hr
      rwa [show x + 2 - 2 * min ((x + 2) / 2) (z + 1) + 1 + 2 * min ((x + 2) / 2) (z + 1) = x + 3 by omega,
        show z + 1 - min ((x + 2) / 2) (z + 1) + 2 + min ((x + 2) / 2) (z + 1) = z + 3 by omega] at this
    | none, x + 3, n, 2 => rw [innerC]; exact semC_pre (m_round_last none x n) (ih 1 (by omega) none (x + 1) (n + 2))
    | none, x + 3, n, 1 => rw [innerC]; exact semC_pre (m_round_w1 none x n) (ih 0 (by omega) none (x + 1) (n + 1))
    | none, x + 3, n, 0 => rw [innerC]; exact semC_of_reach (v := .vis none (x + 1) (n + 2)) (m_final none x n)
    | some c, x + 4, n, z + 3 =>
      rw [innerC]
      have hj1 : 2 * min ((x + 2) / 2) (z + 1) ≤ x + 2 := by
        have := Nat.min_le_left ((x + 2) / 2) (z + 1); omega
      have hj2 : min ((x + 2) / 2) (z + 1) ≤ z + 1 := Nat.min_le_right _ _
      have hr := ih (z + 3 - min ((x + 2) / 2) (z + 1)) (by
        have : 1 ≤ min ((x + 2) / 2) (z + 1) := Nat.le_min.mpr ⟨by omega, by omega⟩
        omega) (some c) (x + 4 - 2 * min ((x + 2) / 2) (z + 1)) (n + 2 * min ((x + 2) / 2) (z + 1))
      have e1 : x + 4 - 2 * min ((x + 2) / 2) (z + 1) = (x + 3 - 2 * min ((x + 2) / 2) (z + 1)) + 1 := by omega
      have e2 : z + 3 - min ((x + 2) / 2) (z + 1) = (z + 1 - min ((x + 2) / 2) (z + 1)) + 2 := by omega
      rw [e1, e2] at hr ⊢
      have := semC_rounds (j := min ((x + 2) / 2) (z + 1)) hr
      rwa [show x + 3 - 2 * min ((x + 2) / 2) (z + 1) + 1 + 2 * min ((x + 2) / 2) (z + 1) = x + 4 by omega,
        show z + 1 - min ((x + 2) / 2) (z + 1) + 2 + min ((x + 2) / 2) (z + 1) = z + 3 by omega] at this
    | some c, x + 4, n, 2 =>
      rw [innerC]; exact semC_pre (m_round_last (some c) (x + 1) n) (ih 1 (by omega) (some c) (x + 2) (n + 2))
    | some c, x + 4, n, 1 =>
      rw [innerC]; exact semC_pre (m_round_w1 (some c) (x + 1) n) (ih 0 (by omega) (some c) (x + 2) (n + 1))
    | some c, x + 4, n, 0 => rw [innerC]; exact semC_of_reach (v := .vis (some c) (x + 2) (n + 2)) (m_final (some c) (x + 1) n)
    | c, 2, n, z + 4 => rw [innerC]; exact semC_pre (m_carry c n z) (ih (z + 2) (by omega) c (2 * n + 4) 1)
    | c, 2, n, 3 => rw [innerC]; exact semC_pre (m_carry_w3 c n) (ih 1 (by omega) c (2 * n + 4) 1)
    | c, 2, n, 2 => rw [innerC]; exact semC_pre (m_carry_w2 c n) (ih 0 (by omega) c (2 * n + 4) 0)
    | c, 2, n, 1 => rw [innerC]; exact semC_of_reach (v := .vis c (2 * n + 4) 0) (m_even c n)
    | c, 2, n, 0 => rw [innerC]; exact semC_of_reach (v := .vis c (2 * n + 5) 0) (m_odd c n)
    | none, 1, n, z + 5 => rw [innerC]; exact semC_pre (m_bracket n z) (ih (z + 2) (by omega) (some (n + 1)) 2 1)
    | none, 1, n, 4 => rw [innerC]; exact semC_pre (m_bracket_w4 n) (ih 1 (by omega) (some (n + 1)) 2 1)
    | none, 1, n, 3 => rw [innerC]; exact semC_pre (m_bracket_w3 n) (ih 0 (by omega) (some (n + 1)) 2 0)
    | none, 1, n, 2 => rw [innerC]; exact semC_of_reach (v := .vis (some (n + 1)) 2 0) (m_bracket_w2 n)
    | none, 1, n + 1, 1 => rw [innerC]; exact semC_of_reach (v := .rs n) (m_restart n)
    | none, 1, 0, 1 => rw [innerC]; trivial
    | none, 1, n, 0 => rw [innerC]; exact semC_of_reach (v := .vis none (2 * n + 7) 0) (m_odd_w0 n)
    | some _, 1, _, _ => rw [innerC]; trivial
    | _, 0, _, _ => rw [innerC]; trivial

/-- The node map with step counts. -/
def FC : Node → Option (Node × Nat)
  | .vis c (a + 2) (z + 2) => innerC c (a + 2) 1 (z + 2)
  | .vis c (a + 2) 1 => innerC c (a + 2) 1 1
  | .vis c (a + 2) 0 => innerC c (a + 2) 0 0
  | .vis _ _ _ => none
  | .rs n => innerC none 2 1 (n + 2)

theorem FC_sem (v : Node) : SemC v.cfg (FC v) := by
  match v with
  | .vis c (a + 2) (z + 2) => exact semC_pre (m_start c a z) (innerC_sem _ c (a + 2) 1)
  | .vis c (a + 2) 1 => exact semC_pre (m_start1 c a) (innerC_sem _ c (a + 2) 1)
  | .vis c (a + 2) 0 => exact semC_pre (m_start0 c a) (innerC_sem _ c (a + 2) 0)
  | .vis _ 0 _ => trivial
  | .vis _ 1 _ => trivial
  | .rs n => exact innerC_sem _ none 2 1

/-- `k` nodes from `v`, adding up the counts to `T`. -/
def runC : Nat → Node → Nat → Option (Node × Nat)
  | 0, v, T => some (v, T)
  | k + 1, v, T => match FC v with
    | none => none
    | some (v', t) => runC k v' (T + t)

theorem runC_sound : ∀ k v T v' T', runC k v T = some (v', T') → ∃ n, T' ≤ T + n ∧ steps n v.cfg = some v'.cfg
  | 0, v, T, v', T', h => by
    simp only [runC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨0, by omega, rfl⟩
  | k + 1, v, T, v', T', h => by
    simp only [runC] at h
    have hs := FC_sem v
    revert h hs
    cases FC v with
    | none => intro h; cases h
    | some r =>
      obtain ⟨w, t⟩ := r
      intro h ⟨n1, hn1, h1⟩
      obtain ⟨n2, hn2, h2⟩ := runC_sound k w _ v' T' h
      exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩

/-- `runC k` from `Tv none 2 0` is defined and totals at least `T`. -/
def reachesT (k T : Nat) : Bool :=
  match runC k (.vis none 2 0) 0 with
  | some (_, T') => decide (T ≤ T')
  | none => false

theorem runs_of_reachesT {k T : Nat} (h : reachesT k T = true) : ∀ s, s ≤ T → ∃ c, steps s init = some c := by
  unfold reachesT at h
  split at h
  · next v T' hr =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨n, hn, hs⟩ := runC_sound k _ 0 v T' hr
    intro s hs'
    have h2 := steps_seq trans blank_to_T hs
    obtain ⟨d, e⟩ : ∃ d, 7 + n = s + d := ⟨7 + n - s, by omega⟩
    rw [e] at h2
    exact steps_le trans h2
  · cases h

end H21883
