import ListProg

/-!
# One long block is enough for a halt

`threes_halt` (`ListProg.lean`) says that a long row of blocks 3 with first block 6 halts.  Such a row comes out of
one single trip: with first block 5 and the two blocks `1, 4k + 4` the next stop is first block 6 and the blocks
`3, …, 3, 2` (`k` times 3), whatever the stack is (`next_one_block`).  So the machine halts from there for every `k`
(`one_block_halts`).  Seen backwards: the uniform row that a halt eats up can have been one long block a trip earlier.
-/

namespace H174142

open TM

theorem ones_comm (j : Nat) : ∀ s, ones j (1 :: s) = 1 :: ones j s := by
  induction j with
  | zero => intro s; rfl
  | succ j ih => intro s; exact ih (1 :: s)

theorem ones_two (j : Nat) (s : List Nat) : ones (2 * (j + 1)) s = 1 :: 1 :: ones (2 * j) s := by
  show ones (2 * j + 1 + 1) s = _
  simp only [ones, ones_comm]

theorem rep_snoc (k : Nat) (l : List Nat) : List.replicate k 3 ++ 3 :: l = 3 :: (List.replicate k 3 ++ l) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

/-- The way back over a row of runs of length 1. -/
theorem pop_ones (st : List Nat) (k : Nat) : ∀ xs,
    pop 1 2 xs (ones (2 * k) (1 :: 3 :: 0 :: 0 :: 1 :: st)) = (1 :: 1 :: st, 6, 3 :: (List.replicate k 3 ++ xs)) := by
  induction k with
  | zero => intro xs; simp [ones, pop]
  | succ k ih =>
    intro xs
    rw [ones_two, pop, ite_eq_right (by decide), ih, rep_snoc]
    rfl

/-- One trip turns one long block into a row of blocks 3. -/
theorem next_one_block (k : Nat) (st : List Nat) :
    next (st, 5, [1, 4 * k + 4]) = (1 :: 1 :: st, 6, List.replicate k 3 ++ [2]) := by
  have h2 : (4 * k + 4) / 2 = 2 * (k + 1) := by omega
  have h3 : (4 * k + 4) % 2 = 0 := by omega
  have h : next (st, 5, [1, 4 * k + 4]) = back (ones (2 * (k + 1)) (3 :: 0 :: 0 :: 1 :: st)) 1 [] := by
    simp [next, out, h2, h3, ones]
  rw [h, ones_two, ← ones_comm]
  cases k with
  | zero => simp [back, hd, ones, pop]
  | succ k =>
    rw [ones_two]
    simp only [back, hd, List.tail]
    rw [pop, ite_eq_right (by decide), pop_ones]
    simp only [List.replicate_succ, List.cons_append]

/-- **One long block halts**: first block 5, the blocks `1, 4k + 4`, any stack. -/
theorem one_block_halts (k : Nat) (st : List Nat) : TM.Halts H174142.trans (cf (st, 5, [1, 4 * k + 4])) :=
  halts_of_next _ (by simp) (by rw [next_one_block]; exact threes_halt k _)

end H174142
