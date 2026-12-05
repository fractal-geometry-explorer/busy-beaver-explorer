import Orbit

/-!
# The endless loop `(q, r) = (2, 3)`

From `E S (p + 1) 2 3` the machine pushes `p + 3`, works on `(1, 1, 1)`, pops back to `(p + 3, 6, 1)`, and after two
ordinary sweeps is at `E S (p + 7) 2 3`, 128 steps later.  So once a round reaches `(q, r) = (2, 3)` the machine never
halts.  This is the second ending of the two-way hunt in `py/ghunt.c`: an argument `x` of the reduced recursion with
`x + 4 = 5 · 2^a`.
-/

namespace H145825

open TM

/-- One turn of the loop: `(p + 1, 2, 3)` to `(p + 7, 2, 3)` in 128 steps, the stack untouched. -/
theorem loop_cycle (S : List Nat) (p : Nat) :
    steps 128 (E S (p + 1) 2 3) = some (E S (p + 7) 2 3) := by
  have h1 : steps 24 (E S (p + 1) 2 3) = some (E ((p + 3) :: S) 1 1 1) := sweep_push S p 0
  have h2 : steps 30 (E ((p + 3) :: S) 1 1 1) = some (E S (p + 3) 6 1) := sweep_pop (p + 3) S 0 0
  have h3 : steps 43 (E S (p + 3) 6 1) = some (E S (p + 5) 4 2) := round S (p + 2) 2 0
  have h4 : steps 31 (E S (p + 5) 4 2) = some (E S (p + 7) 2 3) := round S (p + 4) 0 1
  exact steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4

/-- `k` turns of the loop. -/
theorem loop_iter (S : List Nat) : ∀ k p, steps (128 * k) (E S (p + 1) 2 3) = some (E S (p + 1 + 6 * k) 2 3)
  | 0, p => by simp [steps]
  | k + 1, p => by
    have h := steps_seq trans (loop_cycle S p) (loop_iter S k (p + 6))
    have e1 : 128 + 128 * k = 128 * (k + 1) := by omega
    have e2 : p + 6 + 1 + 6 * k = p + 1 + 6 * (k + 1) := by omega
    rw [e1, e2] at h
    exact h

/-- Once a round reaches `(q, r) = (2, 3)` (with any stack and any `p ≥ 1`) the machine never halts. -/
theorem loop_never (S : List Nat) (p : Nat) : ¬ Halts trans (E S (p + 1) 2 3) :=
  not_halts_of_forall trans (forall_of_unbounded trans (fun m => ∃ k, m = 128 * k)
    (fun n => ⟨128 * n, by omega, n, rfl⟩)
    (fun m ⟨k, hk⟩ => ⟨_, hk ▸ loop_iter S k p⟩))

end H145825
