import Map

/-!
# 1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA: the map `G` with step counts

A round in which a block of `n + 3` ones gives one 1 to each side takes `2n + 11` steps (`l_round`), or 9 when `n = 0`
(`l_three`), so at least `2n + 9`; `j` rounds from a block of `b + 1 + 2j` ones take at least
`roundT b j = 2bj + 2j(j-1) + 9j` steps (`roundsC`).  `cost x` is that bound for the rounds of an `E` node and 0 for an
`S` node, a lower bound for the steps of every application of `G` (`G_cost`).  `runC` follows `G` and adds up the
costs; `runs_of_reachesT` turns the total into a run of the machine from blank tape without a halt.
-/

namespace H139325

open TM

/-- A lower bound for the steps of `j` rounds from a block of `b + 1 + 2j` ones. -/
def roundT (b j : Nat) : Nat := 2 * b * j + 2 * j * (j - 1) + 9 * j

theorem roundT_succ (b j : Nat) : roundT b (j + 1) = (2 * (b + 2 * j) + 9) + roundT b j := by
  unfold roundT
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

theorem round1C (n : Nat) (L R : Tape) : ∃ k, 2 * n + 9 ≤ k ∧
    steps k ⟨L, rep (n + 3) [true] (cons false (cons false R)), .E⟩
      = some ⟨cons true L, rep (n + 1) [true] (cons false (cons false (cons true R))), .E⟩ := by
  cases n with
  | zero => exact ⟨9, by omega, l_three L R⟩
  | succ n =>
    have h := l_round n L R
    rw [ones_cons, ones_cons] at h
    exact ⟨_, by omega, h⟩

theorem roundsC (j : Nat) : ∀ (b : Nat) (L R : Tape), ∃ k, roundT b j ≤ k ∧
    steps k ⟨L, rep (b + 1 + 2 * j) [true] (cons false (cons false R)), .E⟩
      = some ⟨rep j [true] L, rep (b + 1) [true] (cons false (cons false (rep j [true] R))), .E⟩ := by
  induction j with
  | zero => intro b L R; exact ⟨0, by simp [roundT], rfl⟩
  | succ j ih =>
    intro b L R
    obtain ⟨k1, hk1, h1⟩ := round1C (b + 2 * j) L R
    rw [show b + 2 * j + 3 = b + 1 + 2 * (j + 1) by omega, show b + 2 * j + 1 = b + 1 + 2 * j by omega] at h1
    obtain ⟨k2, hk2, h2⟩ := ih b (cons true L) (cons true R)
    rw [ones_cons, ones_cons] at h2
    exact ⟨k1 + k2, by rw [roundT_succ]; omega, steps_seq trans h1 h2⟩

theorem e_oddC (fs : List Nat) (j : Nat) (rest : List Nat) : ∃ k, roundT 0 j ≤ k ∧
    steps k (Node.cfg (.e fs (2 * j + 1) rest)) = some (Node.cfg (.e (2 :: inc j fs) (rest.headD 0 + j) rest.tail)) := by
  obtain ⟨k, hk, h1⟩ := roundsC j 0 (lfin fs) (rbl rest)
  have h2 := l_one (rep j [true] (lfin fs)) (rep j [true] (rbl rest))
  rw [lfin_inc, rbl_shift] at h1 h2
  rw [show 0 + 1 + 2 * j = 2 * j + 1 by omega] at h1
  exact ⟨k + 3, by omega, steps_seq trans h1 h2⟩

theorem e_evenC (fs : List Nat) (j : Nat) (rest : List Nat) : ∃ k, roundT 1 j ≤ k ∧
    steps k (Node.cfg (.e fs (2 * j + 2) rest)) = some (Node.cfg (.s (inc j fs) (rest.headD 0 + j + 3) rest.tail)) := by
  obtain ⟨k, hk, h1⟩ := roundsC j 1 (lfin fs) (rbl rest)
  have h2 := l_two (rep j [true] (lfin fs)) (rep j [true] (rbl rest))
  rw [lfin_inc, rbl_shift] at h1 h2
  rw [show 1 + 1 + 2 * j = 2 * j + 2 by omega] at h1
  exact ⟨k + 10, by omega, steps_seq trans h1 h2⟩

/-- A lower bound for the steps of one application of `G`. -/
def cost : Node → Nat
  | .e _ (b + 1) _ => roundT (b % 2) (b / 2)
  | _ => 0

theorem G_cost (x x' : Node) (h : G x = some x') : ∃ k, cost x ≤ k ∧ steps k x.cfg = some x'.cfg := by
  match x, h with
  | .e fs (b + 1) rest, h =>
    simp only [G] at h
    by_cases hb : b % 2 = 0
    · rw [if_pos hb, Option.some.injEq] at h; subst h
      obtain ⟨k, hk, h⟩ := e_oddC fs (b / 2) rest
      rw [show 2 * (b / 2) + 1 = b + 1 by omega] at h
      exact ⟨k, by simp only [cost, hb]; exact hk, h⟩
    · rw [if_neg hb, Option.some.injEq] at h; subst h
      obtain ⟨k, hk, h⟩ := e_evenC fs (b / 2) rest
      rw [show 2 * (b / 2) + 2 = b + 1 by omega] at h
      exact ⟨k, by simp only [cost, show b % 2 = 1 by omega]; exact hk, h⟩
  | .s fs m rest, h =>
    have hr := G_sem (.s fs m rest)
    rw [h] at hr
    obtain ⟨k, hk⟩ := hr
    exact ⟨k + 1, Nat.zero_le _, hk⟩
  | .e fs 0 rest, h => simp [G] at h

/-- `k` applications of `G` from `x`, adding up the costs to `T`. -/
def runC : Nat → Node → Nat → Option (Node × Nat)
  | 0, x, T => some (x, T)
  | k + 1, x, T => match G x with
    | none => none
    | some y => runC k y (T + cost x)

theorem runC_sound : ∀ k x T x' T', runC k x T = some (x', T') → ∃ n, T' ≤ T + n ∧ steps n x.cfg = some x'.cfg
  | 0, x, T, x', T', h => by
    simp only [runC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨0, by omega, rfl⟩
  | k + 1, x, T, x', T', h => by
    simp only [runC] at h
    cases hx : G x with
    | none => rw [hx] at h; cases h
    | some y =>
      rw [hx] at h
      obtain ⟨n1, hn1, h1⟩ := G_cost x y hx
      obtain ⟨n2, hn2, h2⟩ := runC_sound k y _ x' T' h
      exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩

/-- `runC k` from `s [] 3 []` (blank tape after 8 steps) is defined and totals at least `T`. -/
def reachesT (k T : Nat) : Bool :=
  match runC k (.s [] 3 []) 0 with
  | some (_, T') => decide (T ≤ T')
  | none => false

theorem runs_of_reachesT {k T : Nat} (h : reachesT k T = true) : ∀ s, s ≤ T → ∃ c, steps s init = some c := by
  unfold reachesT at h
  split at h
  · next x T' hr =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨n, hn, hs⟩ := runC_sound k _ 0 x T' hr
    intro s hs'
    have h2 := steps_seq trans blank_start hs
    obtain ⟨d, e⟩ : ∃ d, 8 + n = s + d := ⟨8 + n - s, by omega⟩
    rw [e] at h2
    exact steps_le trans h2
  · cases h

end H139325
