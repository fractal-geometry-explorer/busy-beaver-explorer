import Doubling

/-!
# 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC: the visit map with step counts

A round `Rc c (p+1) k (z+1) -> Rc c p (k+1) z` takes exactly `8k + 8` steps (`round` in `Rules.lean`), so `j` rounds
in a row take exactly `RT k j = 8kj + 4j(j-1) + 8j` (`rounds_eq`).  `innerC` is the sweep map `inner` of `Map.lean`
with all the rounds up to the next carry, reset or end taken at once, and with the steps of those rounds added up
(every other move counted as 0 steps, a lower bound).  `innerC_sem` and `FC_sem` say that this many steps of the
machine do happen; `runC` follows the visits from `S(0, 4, 1)` (blank tape after 43 steps) and adds the counts, and
`runs_of_reachesT` turns the total into a run of the machine without a halt.
-/

namespace H50923

open TM

theorem steq_of {n : Nat} {c c' d d' : Config} (h : steps n d = some d') (e1 : c = d) (e2 : c' = d') :
    steps n c = some c' := by subst e1; subst e2; exact h

/-- One round, with its step count. -/
theorem round_eq (c p k z : Nat) : steps (8 * k + 8) (Rc c (p + 1) k (z + 1)) = some (Rc c p (k + 1) z) := by
  refine steq_of (round k (Lft c p) (rep z [true, false] T4)) rfl ?_
  simp only [Rc, Rt]
  have h := rep_rotate k [true, true] [true, true, true, true] [true, true, true, true] rfl
    (cons true (cons true (cons false (rep z [true, false] T4))))
  simp only [app_cons, app_nil] at h
  rw [h, show (cons true (cons true (cons true (cons true (cons false (rep z [true, false] T4))))))
    = app [true, true, true, true] (cons false (rep z [true, false] T4)) from rfl, rep_app_comm]

/-- The steps of `j` rounds from `k`. -/
def RT (k j : Nat) : Nat := 8 * k * j + 4 * j * (j - 1) + 8 * j

theorem RT_succ (k j : Nat) : RT k (j + 1) = (8 * k + 8) + RT (k + 1) j := by
  unfold RT
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

theorem rounds_eq (j : Nat) : ∀ c p k z, steps (RT k j) (Rc c (p + j) k (z + j)) = some (Rc c p (k + j) z) := by
  induction j with
  | zero => intro c p k z; rfl
  | succ j ih =>
    intro c p k z
    have h1 := round_eq c (p + j) k (z + j)
    have h2 := ih c p (k + 1) z
    rw [show k + 1 + j = k + (j + 1) by omega] at h2
    rw [RT_succ, show p + (j + 1) = p + j + 1 by omega, show z + (j + 1) = z + j + 1 by omega]
    exact steps_seq trans h1 h2

/-- The sweep map with the rounds taken at once, and a lower bound for its steps. -/
def innerC : Nat → Nat → Nat → Nat → Option ((Nat × Nat × Nat) × Nat)
  | c, p + 1, k, z + 1 =>
    (innerC c (p + 1 - min (p + 1) (z + 1)) (k + min (p + 1) (z + 1)) (z + 1 - min (p + 1) (z + 1))).map
      (fun r => (r.1, r.2 + RT k (min (p + 1) (z + 1))))
  | c, p + 1, k, 0 => some ((c, p, 2 * k + 3), 0)
  | c + 1, 0, k, z + 3 => innerC c (2 * k + 2) 1 z
  | c + 1, 0, k, 2 => some ((c, 2 * k + 2, 3), 0)
  | c + 1, 0, k, 1 => some ((c, 2 * k + 3, 1), 0)
  | c + 1, 0, k, 0 => some ((c, 2 * k + 3, 1), 0)
  | 0, 0, k, z + 2 => innerC (2 * k + 2) 1 0 z
  | 0, 0, k, 1 => some ((2 * k + 2, 1, 1), 0)
  | 0, 0, _, 0 => none
termination_by _ _ _ z => z
decreasing_by all_goals (first | omega | (rw [Nat.min_def]; split <;> omega))

/-- What `innerC` claims: the visit it gives is reached in at least the steps it counts. -/
def SemC (x : Config) : Option ((Nat × Nat × Nat) × Nat) → Prop
  | some ((c, p, b), T) => ∃ n, T ≤ n ∧ steps n x = some (S c p b)
  | none => True

theorem semC_of_reach {x : Config} {c p b : Nat} (h : Reach x (S c p b)) : SemC x (some ((c, p, b), 0)) := by
  obtain ⟨n, h⟩ := h; exact ⟨n + 1, Nat.zero_le _, h⟩

theorem semC_pre {x y : Config} {o : Option ((Nat × Nat × Nat) × Nat)} (h : Reach x y) (hy : SemC y o) : SemC x o := by
  match o, hy with
  | none, _ => trivial
  | some ((c, p, b), T), ⟨m, hm, h2⟩ => obtain ⟨n, h1⟩ := h; exact ⟨n + 1 + m, by omega, steps_seq trans h1 h2⟩

theorem innerC_sem (z : Nat) : ∀ c p k, SemC (Rc c p k z) (innerC c p k z) := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro c p k
    match c, p, z with
    | c, p + 1, z + 1 =>
      rw [innerC]
      have hj1 : min (p + 1) (z + 1) ≤ p + 1 := Nat.min_le_left _ _
      have hj2 : min (p + 1) (z + 1) ≤ z + 1 := Nat.min_le_right _ _
      have hj0 : 1 ≤ min (p + 1) (z + 1) := Nat.le_min.mpr ⟨by omega, by omega⟩
      have hr := ih (z + 1 - min (p + 1) (z + 1)) (by omega) c (p + 1 - min (p + 1) (z + 1)) (k + min (p + 1) (z + 1))
      have h1 := rounds_eq (min (p + 1) (z + 1)) c (p + 1 - min (p + 1) (z + 1)) k (z + 1 - min (p + 1) (z + 1))
      rw [show p + 1 - min (p + 1) (z + 1) + min (p + 1) (z + 1) = p + 1 by omega,
        show z + 1 - min (p + 1) (z + 1) + min (p + 1) (z + 1) = z + 1 by omega] at h1
      revert hr
      cases innerC c (p + 1 - min (p + 1) (z + 1)) (k + min (p + 1) (z + 1)) (z + 1 - min (p + 1) (z + 1)) with
      | none => intro _; trivial
      | some r =>
        obtain ⟨⟨c', p', b'⟩, T⟩ := r
        rintro ⟨m, hm, h2⟩
        exact ⟨_ + m, by omega, steps_seq trans h1 h2⟩
    | c, p + 1, 0 => rw [innerC]; exact semC_of_reach (r_final c p k)
    | c + 1, 0, z + 3 => rw [innerC]; exact semC_pre (r_carry c k z) (ih z (by omega) c (2 * k + 2) 1)
    | c + 1, 0, 2 => rw [innerC]; exact semC_of_reach (r_carry2 c k)
    | c + 1, 0, 1 => rw [innerC]; exact semC_of_reach (r_carry1 c k)
    | c + 1, 0, 0 => rw [innerC]; exact semC_of_reach (r_carry0 c k)
    | 0, 0, z + 2 => rw [innerC]; exact semC_pre (r_reset k z) (ih z (by omega) (2 * k + 2) 1 0)
    | 0, 0, 1 => rw [innerC]; exact semC_of_reach (r_reset1 k)
    | 0, 0, 0 => rw [innerC]; trivial

/-- The visit map with step counts. -/
def FC : Nat × Nat × Nat → Option ((Nat × Nat × Nat) × Nat)
  | (c, p, 0) => some ((c, p, 1), 0)
  | (c, p, n + 1) => innerC c p 0 n

theorem FC_sem (v : Nat × Nat × Nat) : SemC (S v.1 v.2.1 v.2.2) (FC v) := by
  obtain ⟨c, p, b⟩ := v
  cases b with
  | zero => exact semC_of_reach (r_start0 c p)
  | succ n => exact semC_pre (r_start c p n) (innerC_sem n c p 0)

/-- `k` visits from `v`, adding up the counts to `T`. -/
def runC : Nat → Nat × Nat × Nat → Nat → Option ((Nat × Nat × Nat) × Nat)
  | 0, v, T => some (v, T)
  | k + 1, v, T => match FC v with
    | none => none
    | some (v', t) => runC k v' (T + t)

theorem runC_sound : ∀ k v T v' T', runC k v T = some (v', T') →
    ∃ n, T' ≤ T + n ∧ steps n (S v.1 v.2.1 v.2.2) = some (S v'.1 v'.2.1 v'.2.2)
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
      obtain ⟨⟨c, p, b⟩, t⟩ := r
      intro h ⟨n1, hn1, h1⟩
      obtain ⟨n2, hn2, h2⟩ := runC_sound k (c, p, b) _ v' T' h
      exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩

/-- `runC k` from the visit `(0, 1, 1)` is defined and totals at least `T`. -/
def reachesT (k T : Nat) : Bool :=
  match runC k (0, 1, 1) 0 with
  | some (_, T') => decide (T ≤ T')
  | none => false

theorem runs_of_reachesT {k T : Nat} (h : reachesT k T = true) : ∀ s, s ≤ T → ∃ c, steps s init = some c := by
  unfold reachesT at h
  split at h
  · next v T' hr =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨n, hn, hs⟩ := runC_sound k _ 0 v T' hr
    intro s hs'
    have h2 := steps_seq trans blank_to_S hs
    obtain ⟨d, e⟩ : ∃ d, 43 + n = s + d := ⟨43 + n - s, by omega⟩
    rw [e] at h2
    exact steps_le trans h2
  · cases h

end H50923
