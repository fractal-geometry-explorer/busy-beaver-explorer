import AtmFast

/-! Steps of the Turing machine behind the moves of the arithmetic machine of 1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB.

A plain glider on a first block of `b + 1` cells takes exactly `6 b + 16` steps (`glider_steps`), so `j` of them in a row
take `j (6 b + 16) + 3 j (j - 1)` (`pops_steps`).  `cost` counts these for the moves of `fast` that take a whole run of
gliders, and 1 for every other move; so `runC`, which adds up the costs, gives a proved lower bound on the number of
steps (`runC_reach`), close to the true number because nearly all steps are spent on gliders.  The same file is used for
the twin machine. -/

namespace H77933

open TM

/-- One plain glider, with its exact number of steps. -/
theorem glider_steps (r : Nat) (sp : Sep) (S : List (Nat × Sep)) (b c : Nat) (B : List Nat) :
    steps (6 * b + 16) (AState.cfg ⟨(r + 2, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩) =
      some (AState.cfg ⟨(r, sp) :: S, true, (b + 2) :: (c + 4) :: B⟩) := by
  cases b with
  | zero =>
    have := a_pop1 1 (cons true (leftOf ((r, sp) :: S))) (rep c [true] (rightOf B))
    simp only [AState.cfg, if_true, leftOf_succ, rightOf_cons, rep_succ, rep_zero, app_cons, app_nil] at this ⊢
    exact this
  | succ p =>
    have := a_pop 1 p (cons true (leftOf ((r, sp) :: S))) (rep c [true] (rightOf B))
    simp only [AState.cfg, if_true, leftOf_succ, rightOf_cons, rep_succ, rep_zero, app_cons, app_nil] at this ⊢
    exact steps_congr trans (by omega) this

/-- `j` plain gliders, with their exact number of steps. -/
theorem pops_steps (sp : Sep) (S : List (Nat × Sep)) (B : List Nat) : ∀ (j r b c : Nat),
    steps (j * (6 * b + 16) + 3 * (j * (j - 1))) (AState.cfg ⟨(r + 2 * j, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩) =
      some (AState.cfg ⟨(r, sp) :: S, true, (b + 1 + j) :: (c + 1 + 3 * j) :: B⟩) := by
  intro j
  induction j with
  | zero => intro r b c; simp [steps]
  | succ j ih =>
    intro r b c
    have h1 := glider_steps (r + 2 * j) sp S b c B
    have h2 := ih r (b + 1) (c + 3)
    rw [show b + 1 + 1 + j = b + 1 + (j + 1) by omega, show c + 3 + 1 + 3 * j = c + 1 + 3 * (j + 1) by omega] at h2
    refine steps_congr trans ?_ (steps_seq trans h1 h2)
    cases j with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

/-- A lower bound for the steps of a move of `fast`: exact for a run of gliders, 1 otherwise. -/
def cost : AState → Nat
  | ⟨(r + 4, _) :: _, true, (b + 1) :: (_ + 1) :: _⟩ =>
    (r + 4) / 2 * (6 * b + 16) + 3 * ((r + 4) / 2 * ((r + 4) / 2 - 1))
  | _ => 1

theorem fast_steps (a a' : AState) (h : fast a = some a') : ∃ t, cost a ≤ t ∧ steps t a.cfg = some a'.cfg := by
  unfold fast at h
  split at h
  · rename_i r sp S b c B
    cases h
    have := pops_steps sp S B ((r + 4) / 2) ((r + 4) % 2) b c
    rw [show (r + 4) % 2 + 2 * ((r + 4) / 2) = r + 4 by omega] at this
    exact ⟨_, Nat.le_refl _, this⟩
  · rename_i hne
    obtain ⟨n, hn⟩ := next_sound a a' h
    refine ⟨n + 1, ?_, hn⟩
    unfold cost
    split
    · exact absurd rfl (hne _ _ _ _ _ _)
    · omega

def large : Nat := 1000000000000000000

/-- `K` moves of `fast`, adding up the costs in `lo`, which is emptied into `hi` when it gets large (so that nearly all
additions are of machine words). -/
def runC : Nat → AState → Nat → Nat → Option (AState × Nat)
  | 0, a, hi, lo => some (a, hi + lo)
  | K + 1, a, hi, lo =>
    match fast a with
    | none => none
    | some a' => if lo < large then runC K a' hi (lo + cost a) else runC K a' (hi + lo) (cost a)

theorem runC_reach : ∀ (K : Nat) (a a' : AState) (hi lo c : Nat), runC K a hi lo = some (a', c) →
    ∃ t, c ≤ hi + lo + t ∧ steps t a.cfg = some a'.cfg := by
  intro K
  induction K with
  | zero => intro a a' hi lo c h; cases h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ K ih =>
    intro a a' hi lo c h
    simp only [runC] at h
    cases e : fast a with
    | none => rw [e] at h; cases h
    | some a₁ =>
      rw [e] at h
      obtain ⟨t, ht, hs⟩ := fast_steps a a₁ e
      dsimp only at h
      split at h
      · obtain ⟨u, hu, hv⟩ := ih a₁ a' _ _ c h
        exact ⟨t + u, by omega, steps_seq trans hs hv⟩
      · obtain ⟨u, hu, hv⟩ := ih a₁ a' _ _ c h
        exact ⟨t + u, by omega, steps_seq trans hs hv⟩

/-- Whether `K` moves stay inside the rules and cost at least `N` steps. -/
def runs (K N : Nat) : Bool :=
  match runC K start 0 284 with
  | none => false
  | some (_, c) => decide (N ≤ c)

/-- **Bounded run.** If `runs K N` evaluates to `true`, the machine makes `N` steps from blank tape without halting. -/
theorem runs_ok {K N : Nat} (h : runs K N = true) : ∃ c, steps N init = some c := by
  unfold runs at h
  split at h
  · cases h
  · rename_i a c e
    obtain ⟨t, ht, hs⟩ := runC_reach K start a 0 284 c e
    have h2 := steps_seq trans init_start hs
    have hN := of_decide_eq_true h
    rw [show 284 + t = N + (284 + t - N) by omega] at h2
    exact steps_le trans h2

theorem no_halt_kernel : ∃ c, steps (10 ^ 11) init = some c := runs_ok (K := 20000) (by decide +kernel)

end H77933
