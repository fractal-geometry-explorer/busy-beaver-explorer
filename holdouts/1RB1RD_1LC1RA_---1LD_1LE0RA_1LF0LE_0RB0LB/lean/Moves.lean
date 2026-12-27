import Rules

/-!
# 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB: a visit is one recursive rule

At a visit the tape is `Z x_k 1 ... x_1 1 x_0 1 B>` and blank, so it is a list of bits `x_0 x_1 ...`, nearest the head first.
Three moves act on such a list from its near end:

    b (0 :: xs) = 0 :: d xs         b (1 :: xs) = 1 :: xs
    d (0 :: xs) = 1 :: e xs         d (1 :: xs) = 0 :: xs
    e (0 :: xs) = 1 :: b xs         e (1 :: xs) = 0 :: d (e xs)

and the whole visit is `xs ↦ 0 :: d xs` (`visit_next`), for every list on which `d` ends before the end of the list. What a
move does to the first k bits never depends on the bits behind them. The block of words `0100` at the near end is inert, and
four visits add one word to it and apply `d, e, e, d, b` to the rest (`period`).
-/

namespace H44742

open TM

/-- The three moves: the head comes from the right onto the first bit in state B, D or E. -/
inductive Mv where
  | b | d | e
  deriving DecidableEq, Repr

def Mv.st : Mv → St | .b => .B | .d => .D | .e => .E

/-- The list as a left tape: each bit has a 1 behind it. -/
def lt : List Bool → Tape → Tape
  | [], Z => Z
  | x :: xs, Z => cons x (cons true (lt xs Z))

theorem lt_append (xs ys : List Bool) (Z) : lt (xs ++ ys) Z = lt xs (lt ys Z) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, lt, ih]

/-- `Act q xs ys n`: the move `q` turns `xs` into `ys` in `n` steps, without needing more than the list. -/
inductive Act : Mv → List Bool → List Bool → Nat → Prop
  | b1 {xs} : Act .b (true :: xs) (true :: xs) 1
  | b0 {xs ys n} (h : Act .d xs ys n) : Act .b (false :: xs) (false :: ys) (2 + n + 2)
  | d1 {xs} : Act .d (true :: xs) (false :: xs) 1
  | d0 {xs ys n} (h : Act .e xs ys n) : Act .d (false :: xs) (true :: ys) (2 + n + 2)
  | e0 {xs ys n} (h : Act .b xs ys n) : Act .e (false :: xs) (true :: ys) (2 + n + 2)
  | e1 {xs ys zs n m} (h : Act .e xs ys n) (g : Act .d ys zs m) : Act .e (true :: xs) (false :: zs) (2 + n + 3 + m + 2)

/-- The moves are runs of the machine, whatever lies behind the list (`Z`) and right of the head (`R`). -/
theorem Act.run {q xs ys n} (h : Act q xs ys n) (Z R : Tape) :
    steps n ⟨tail (lt xs Z), cons (lt xs Z 0) R, q.st⟩ = some ⟨lt ys Z, R, .A⟩ := by
  induction h generalizing R with
  | b1 => rfl
  | d1 => rfl
  | b0 _ ih => exact steps_seq trans (steps_seq trans (b := _) rfl (ih (cons true (cons true R)))) rfl
  | d0 _ ih => exact steps_seq trans (steps_seq trans (b := _) rfl (ih (cons false (cons true R)))) rfl
  | e0 _ ih => exact steps_seq trans (steps_seq trans (b := _) rfl (ih (cons false (cons true R)))) rfl
  | e1 _ _ ih ig =>
    exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (b := _) rfl
      (ih (cons false (cons false R)))) rfl) (ig (cons true (cons true R)))) rfl

/-- A visit: the head is about to extend the tape to the right. -/
def vis (xs : List Bool) (Z : Tape) : Config := ⟨cons true (lt xs Z), blank, .B⟩

theorem A_blank (l : Tape) : steps 1 ⟨l, blank, .A⟩ = some ⟨cons true l, blank, .B⟩ := rfl

/-- **One visit is `xs ↦ 0 :: d xs`.** -/
theorem visit_next {xs ys n} (h : Act .d xs ys n) (Z) :
    steps (2 + n + 2 + 1) (vis xs Z) = some (vis (false :: ys) Z) :=
  steps_seq trans (steps_seq trans (steps_seq trans (b := _) rfl (h.run Z (cons true (cons true blank)))) rfl) (A_blank _)

/-- Several moves one after the other; the steps are not counted. -/
inductive Acts : List Mv → List Bool → List Bool → Prop
  | nil {xs} : Acts [] xs xs
  | cons {q w xs ys zs n} (h : Act q xs ys n) (g : Acts w ys zs) : Acts (q :: w) xs zs

theorem Acts.append {v w xs ys zs} (h : Acts v xs ys) (g : Acts w ys zs) : Acts (v ++ w) xs zs := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

theorem Acts.split {v w xs zs} (h : Acts (v ++ w) xs zs) : ∃ ys, Acts v xs ys ∧ Acts w ys zs := by
  induction v generalizing xs with
  | nil => exact ⟨xs, .nil, h⟩
  | cons q v ih =>
    cases h with
    | cons h g => obtain ⟨ys, a, b⟩ := ih g; exact ⟨ys, .cons h a, b⟩

/-- What one move does to one bit, and the moves it sends to the rest. -/
def sec : Mv → Bool → Bool × List Mv
  | .b, false => (false, [.d]) | .b, true => (true, [])
  | .d, false => (true, [.e]) | .d, true => (false, [])
  | .e, false => (true, [.b]) | .e, true => (false, [.e, .d])

theorem sec_ok {q x xs ys} (h : Acts (sec q x).2 xs ys) : ∃ n, Act q (x :: xs) ((sec q x).1 :: ys) n := by
  cases q <;> cases x <;> simp only [sec] at h ⊢ <;> cases h
  all_goals first | exact ⟨_, .b1⟩ | exact ⟨_, .d1⟩ | skip
  all_goals (rename_i h g; cases g)
  all_goals first | exact ⟨_, .b0 h⟩ | exact ⟨_, .d0 h⟩ | exact ⟨_, .e0 h⟩ | skip
  all_goals (rename_i h' g; cases g; exact ⟨_, .e1 h h'⟩)

/-- A row of moves on one bit. -/
def bitRow (x : Bool) : List Mv → Bool × List Mv
  | [] => (x, [])
  | q :: w => ((bitRow (sec q x).1 w).1, (sec q x).2 ++ (bitRow (sec q x).1 w).2)

/-- A row of moves on several bits: the new bits, and the moves that go on behind them. -/
def row : List Bool → List Mv → List Bool × List Mv
  | [], w => ([], w)
  | x :: c, w => ((bitRow x w).1 :: (row c (bitRow x w).2).1, (row c (bitRow x w).2).2)

theorem bitRow_ok {w x xs ys} (h : Acts (bitRow x w).2 xs ys) : Acts w (x :: xs) ((bitRow x w).1 :: ys) := by
  induction w generalizing x xs with
  | nil => cases h; exact .nil
  | cons q w ih =>
    obtain ⟨zs, h1, h2⟩ := h.split
    obtain ⟨n, h1⟩ := sec_ok h1
    exact .cons h1 (ih h2)

theorem row_ok {c w xs ys} (h : Acts (row c w).2 xs ys) : Acts w (c ++ xs) ((row c w).1 ++ ys) := by
  induction c generalizing w with
  | nil => exact h
  | cons x c ih => exact bitRow_ok (ih h)

/-! ## The block and four visits -/

/-- `n` words `0100` in front of `xs`. -/
def blk : Nat → List Bool → List Bool
  | 0, xs => xs
  | n + 1, xs => false :: true :: false :: false :: blk n xs

def blk' : Nat → List Bool → List Bool
  | 0, xs => xs
  | n + 1, xs => true :: false :: false :: false :: blk' n xs

theorem Act.block {xs ys n} (h : Act .d xs ys n) (k) : Act .d (blk k xs) (blk' k ys) (20 * k + n) := by
  induction k with
  | zero => simpa [blk, blk'] using h
  | succ k ih =>
    have := Act.d0 (.e1 (.e0 (.b0 ih)) .d1)
    rwa [show 2 + (2 + (2 + (2 + (20 * k + n) + 2) + 2) + 3 + 1 + 2) + 2 = 20 * (k + 1) + n by omega] at this

theorem blk_rot (k xs) : false :: blk' k xs = blk k (false :: xs) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blk, blk', ih]

theorem blk_snoc (k xs) : blk k (false :: true :: false :: false :: xs) = blk (k + 1) xs := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blk] at ih ⊢; rw [ih]

/-- **The block is inert**: a visit leaves it alone and does to the rest what it would do without it. -/
theorem visit_block {xs ys n} (h : Act .d xs ys n) (k Z) :
    steps (20 * k + n + 5) (vis (blk k xs) Z) = some (vis (blk k (false :: ys)) Z) := by
  have := visit_next (h.block k) Z
  rw [blk_rot] at this
  exact steps_congr trans (by omega) this

/-- The moves of four visits. -/
def four : List Mv := [.d, .e, .e, .d, .b]

/-- **Four visits**: one more word `0100`, and `d, e, e, d, b` on the rest. -/
theorem period {xs ys} (h : Acts four xs ys) (k Z) :
    ∃ n, 80 * k ≤ n ∧ steps n (vis (blk k xs) Z) = some (vis (blk (k + 1) ys) Z) := by
  cases h with | cons h1 h =>
  cases h with | cons h2 h =>
  cases h with | cons h3 h =>
  cases h with | cons h4 h =>
  cases h with | cons h5 h =>
  cases h
  have r := steps_seq trans (steps_seq trans (steps_seq trans (visit_block h1 k Z) (visit_block (.d0 h2) k Z))
    (visit_block (.d0 (.e1 h3 h4)) k Z)) (visit_block (.d0 (.e1 (.e0 h5) .d1)) k Z)
  rw [blk_snoc] at r
  exact ⟨_, by omega, r⟩

/-- `w` written `n` times. -/
def rpt : Nat → List Mv → List Mv
  | 0, _ => []
  | n + 1, w => w ++ rpt n w

theorem rpt_add (a b w) : rpt (a + b) w = rpt a w ++ rpt b w := by
  induction a with
  | zero => simp [rpt]
  | succ a ih => rw [Nat.succ_add]; simp only [rpt, ih, List.append_assoc]

theorem rpt_mul (a b w) : rpt (a * b) w = rpt a (rpt b w) := by
  induction a with
  | zero => simp [rpt]
  | succ a ih => rw [Nat.succ_mul, Nat.add_comm, rpt_add, ih]; rfl

/-- `4 N` visits take at least `40 N (N - 1)` steps. -/
theorem periods {N xs ys} (h : Acts (rpt N four) xs ys) (k Z) :
    ∃ n, 40 * (N * N) + 80 * (k * N) ≤ n + 40 * N ∧ steps n (vis (blk k xs) Z) = some (vis (blk (k + N) ys) Z) := by
  induction N generalizing k xs with
  | zero => cases h; exact ⟨0, by omega, rfl⟩
  | succ N ih =>
    obtain ⟨zs, h1, h2⟩ := Acts.split h
    obtain ⟨n, hn, r⟩ := period h1 k Z
    obtain ⟨m, hm, s⟩ := ih h2 (k + 1)
    refine ⟨n + m, ?_, ?_⟩
    · have e1 : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by simp only [Nat.add_mul, Nat.mul_add]; omega
      have e2 : (k + 1) * N = k * N + N := by rw [Nat.add_mul]; omega
      have e3 : k * (N + 1) = k * N + k := by rw [Nat.mul_add]; omega
      rw [e1, e3]; rw [e2] at hm; omega
    · rw [show k + (N + 1) = k + 1 + N by omega]; exact steps_seq trans r s

end H44742
#print axioms H44742.visit_next
#print axioms H44742.periods
