import Reduce

/-!
# The halting depth `h(u)`

With `z = x + 4 = u * 2^a` (`u` odd), the argument `x = 2y + 4` of the recursion `G` descends to `y = x/2 − 2`, i.e.
`z ↦ z/2`.  So the arguments with the same odd part `u` form a tower `y_0 = u − 4, y_{a+1} = 2 y_a + 4`, and the
call at depth `a + 1` first evaluates the call at depth `a`, then one more sub-call `G (1 + G y_a)` (`G_tower`).

Consequences proved here: once some depth halts, every deeper one halts (`G_halt_up`, `G_halt_up_iter`); the same
for the endless loop (`G_loop_up`, `G_loop_up_iter`).  So for each odd part `u` the depths `a` at which
`x + 4 = u * 2^a` halts form an up-set `{a | a ≥ h(u)}`: the halting depth `h(u)` of
`/mnt/project-files/g-hdepth` (tabulated for every odd `u < 10^6`) is well defined, and an argument halts exactly
when its depth reaches `h` of its odd part.
-/

namespace H145825

/-- One level of the tower: the call at `2y + 4` is the call at `y`, then `G (1 + G y)`. -/
theorem G_tower (f y : Nat) (hy : 2 ≤ y) :
    G (f + 1) (2 * y + 4) = (G f y).bind fun a => (G f (a + 1)).bind fun b => .val (2 * y + 4 + b) := by
  simp only [G]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have : (2 * y + 4) / 2 - 2 = y := by omega
  rw [this]

/-- `G` meets a halt only at an argument of at least 4. -/
theorem G_halt_ge (f y : Nat) (h : G f y = .halt) : 4 ≤ y := by
  apply Nat.le_of_not_lt; intro hy
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl <;> cases f <;> simp [G] at h

theorem G_loop_ge (f y : Nat) (h : G f y = .loop) : 4 ≤ y := by
  apply Nat.le_of_not_lt; intro hy
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl <;> cases f <;> simp [G] at h

/-- A halt at depth `a` is a halt at depth `a + 1`. -/
theorem G_halt_up (f y : Nat) (h : G f y = .halt) : G (f + 1) (2 * y + 4) = .halt := by
  rw [G_tower f y (by have := G_halt_ge f y h; omega), h]; rfl

/-- An endless loop at depth `a` is one at depth `a + 1`. -/
theorem G_loop_up (f y : Nat) (h : G f y = .loop) : G (f + 1) (2 * y + 4) = .loop := by
  rw [G_tower f y (by have := G_loop_ge f y h; omega), h]; rfl

/-- The argument `k` levels above `y` in its tower: `x + 4` multiplied by `2^k`. -/
def up : Nat → Nat → Nat
  | 0, y => y
  | k + 1, y => 2 * up k y + 4

theorem up_add4 (k y : Nat) : up k y + 4 = (y + 4) * 2 ^ k := by
  induction k with
  | zero => simp [up]
  | succ k ih => simp only [up, Nat.pow_succ]; rw [← Nat.mul_assoc, ← ih]; omega

theorem G_halt_up_iter (f y : Nat) (h : G f y = .halt) : ∀ k, G (f + k) (up k y) = .halt := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih => exact G_halt_up _ _ ih

theorem G_loop_up_iter (f y : Nat) (h : G f y = .loop) : ∀ k, G (f + k) (up k y) = .loop := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih => exact G_loop_up _ _ ih

/-- Depth form: if `x + 4 = u * 2^a` halts, so does `x' + 4 = u * 2^(a + k)` for every `k`. -/
theorem halt_depth_up (f u a k : Nat) (h : G f (u * 2 ^ a - 4) = .halt) :
    G (f + k) (u * 2 ^ (a + k) - 4) = .halt := by
  have h4 := G_halt_ge f _ h
  have e : u * 2 ^ (a + k) - 4 = up k (u * 2 ^ a - 4) := by
    have := up_add4 k (u * 2 ^ a - 4)
    have e1 : u * 2 ^ a - 4 + 4 = u * 2 ^ a := by omega
    rw [e1] at this
    rw [Nat.pow_add, ← Nat.mul_assoc]; omega
  rw [e]; exact G_halt_up_iter f _ h k

theorem loop_depth_up (f u a k : Nat) (h : G f (u * 2 ^ a - 4) = .loop) :
    G (f + k) (u * 2 ^ (a + k) - 4) = .loop := by
  have h4 := G_loop_ge f _ h
  have e : u * 2 ^ (a + k) - 4 = up k (u * 2 ^ a - 4) := by
    have := up_add4 k (u * 2 ^ a - 4)
    have e1 : u * 2 ^ a - 4 + 4 = u * 2 ^ a := by omega
    rw [e1] at this
    rw [Nat.pow_add, ← Nat.mul_assoc]; omega
  rw [e]; exact G_loop_up_iter f _ h k

/-! Small entries of the table, by the kernel: `h(9) = h(17) = h(21) = 1`, `h(7) = 2`, `h(3) = 4`, `h(11) = 16`
(the depth where `x + 4 = u * 2^a` first halts; the one below it gives a value). -/
theorem h9 : G 50 (9 * 2 - 4) = .halt ∧ isVal (G 50 (9 - 4)) = true := by decide
theorem h17 : G 50 (17 * 2 - 4) = .halt ∧ isVal (G 50 (17 - 4)) = true := by decide
theorem h21 : G 50 (21 * 2 - 4) = .halt ∧ isVal (G 50 (21 - 4)) = true := by decide
theorem h7 : G 50 (7 * 4 - 4) = .halt ∧ isVal (G 50 (7 * 2 - 4)) = true := by decide
theorem h3 : G 50 (3 * 16 - 4) = .halt ∧ isVal (G 50 (3 * 8 - 4)) = true := by decide
theorem h11 : G 200 (11 * 2 ^ 16 - 4) = .halt ∧ isVal (G 200 (11 * 2 ^ 15 - 4)) = true := by native_decide

end H145825
