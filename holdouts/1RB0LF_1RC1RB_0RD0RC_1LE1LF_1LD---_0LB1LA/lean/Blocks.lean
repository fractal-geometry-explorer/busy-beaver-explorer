import Rules
import TM.Hybrid
import TM.Insert

/-!
# 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA: the machine as a program on a list of block lengths

At a sample (C on the last 0, once a sweep) the tape is `1^on 0^zn ... 1^o1 0^z1 1^K 0^Z`: a list `[(o1, z1), ...]` of
blocks and gaps, nearest the long block first, the long block `K` and the `Z` zeros it has given back.

* `op L k` is one sweep seen from a block of length `k >= 3` with the list `L` on its left.  An even block eats a cell
  of the gap next to it.  An odd block loses 3 and puts a new block `1^2 0^3` in the gap, or lengthens the next block
  when the gap is 3 or 4; when the gap is 2 the next block, one longer, is swept by the same rule (the carry).
* `core` adds the end of a phase: at `K = 2` the zeros become the new long block.  With an even number of zeros the
  machine halts.
* `next`: a long block that is used up (`K = 0`) first hands over to the next block of the list, whose gap joins `Z`.

`sweep_op` is the sweep for every list, `halts_iff_program` the statement for the run from blank tape: the machine
halts if and only if the program does, which can only happen after `K = 0` next to an odd gap (`halt_only`).
-/

namespace H116372

open TM

/-- `n` ones. -/
abbrev ones (n : Nat) (X : Tape) : Tape := rep n [true] X
/-- `n` zeros. -/
abbrev zeros (n : Nat) (X : Tape) : Tape := rep n [false] X

theorem ones_cons (n : Nat) (X : Tape) : ones n (cons true X) = cons true (ones n X) := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (ones n (cons true X)) = _; rw [ih]; rfl

theorem zeros_cons (n : Nat) (X : Tape) : zeros n (cons false X) = cons false (zeros n X) := by
  induction n with
  | zero => rfl
  | succ n ih => show cons false (zeros n (cons false X)) = _; rw [ih]; rfl

theorem ones_two (n : Nat) (X : Tape) : rep n [true, true] X = ones (2 * n) X := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (cons true (rep n [true, true] X)) = _; rw [ih]; rfl

theorem zeros_two (n : Nat) (X : Tape) : rep n [false, false] X = zeros (2 * n) X := by
  induction n with
  | zero => rfl
  | succ n ih => show cons false (cons false (rep n [false, false] X)) = _; rw [ih]; rfl

theorem ones_add (a b : Nat) (X : Tape) : ones a (ones b X) = ones (a + b) X := (rep_add a b _ X).symm
theorem zeros_add (a b : Nat) (X : Tape) : zeros a (zeros b X) = zeros (a + b) X := (rep_add a b _ X).symm

/-- Reachable. -/
def Rch (a b : Config) : Prop := ∃ n, steps n a = some b

theorem Rch.refl (a : Config) : Rch a a := ⟨0, rfl⟩

theorem Rch.trans {a b c : Config} (h : Rch a b) (h' : Rch b c) : Rch a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'; exact ⟨n + m, steps_seq H116372.trans h h'⟩

/-- Reachable in at least one step. -/
def Rch1 (a b : Config) : Prop := ∃ n, steps (n + 1) a = some b

theorem Rch1.trans {a b c : Config} (h : Rch1 a b) (h' : Rch b c) : Rch1 a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  exact ⟨n + m, steps_congr H116372.trans (a := (n + 1) + m) (by omega) (steps_seq H116372.trans h h')⟩

/-- Blocks and gaps, nearest the long block first. -/
abbrev Blocks := List (Nat × Nat)

/-- The tape left of the long block. -/
def enc : Blocks → Tape
  | [] => blank
  | (o, z) :: L => zeros z (ones o (enc L))

/-- The carry: block length `r.2` with gap 4 in front of `r.1`; a block that is used up joins its two gaps. -/
def push : Blocks → Nat → Blocks
  | (o, z) :: M, 0 => (o, z + 4) :: M
  | [], 0 => []
  | M, o + 1 => (o + 1, 4) :: M

/-- One sweep at a block of length `k`. -/
def op : Blocks → Nat → Blocks × Nat
  | [], k => if k % 2 = 0 then ([], k - 1) else ([(2, 3)], k - 3)
  | (o, z) :: L, k =>
    if z = 1 then (L, k + o - 1)
    else if k % 2 = 0 then ((o, z - 1) :: L, k - 1)
    else if z = 2 then (push (op L (o + 1)).1 (op L (o + 1)).2, k - 3)
    else if z = 3 then ((o + 1, 3) :: L, k - 3)
    else if z = 4 then ((o + 2, 3) :: L, k - 3)
    else ((2, 3) :: (o, z - 4) :: L, k - 3)

theorem op_cons (o z : Nat) (L : Blocks) (k : Nat) : op ((o, z) :: L) k =
    if z = 1 then (L, k + o - 1)
    else if k % 2 = 0 then ((o, z - 1) :: L, k - 1)
    else if z = 2 then (push (op L (o + 1)).1 (op L (o + 1)).2, k - 3)
    else if z = 3 then ((o + 1, 3) :: L, k - 3)
    else if z = 4 then ((o + 2, 3) :: L, k - 3)
    else ((2, 3) :: (o, z - 4) :: L, k - 3) := by rw [op]

/-- Every block has at least 2 cells and every gap at least 1. -/
def Good (L : Blocks) : Prop := ∀ p ∈ L, 2 ≤ p.1 ∧ 1 ≤ p.2

theorem Good.tail {p : Nat × Nat} {L : Blocks} (h : Good (p :: L)) : Good L :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)
theorem Good.head {o z : Nat} {L : Blocks} (h : Good ((o, z) :: L)) : 2 ≤ o ∧ 1 ≤ z := h (o, z) (List.mem_cons_self ..)
theorem Good.cons {o z : Nat} {L : Blocks} (h : Good L) (ho : 2 ≤ o) (hz : 1 ≤ z) : Good ((o, z) :: L) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨ho, hz⟩
  · exact h p hp
theorem good_nil : Good [] := fun _ h => absurd h (List.not_mem_nil)

/-- `op` keeps lists good; it never leaves a block of length 1, and an empty block only next to a gap. -/
theorem op_good : ∀ (L : Blocks) (k : Nat), Good L → 3 ≤ k →
    Good (op L k).1 ∧ (op L k).2 ≠ 1 ∧ ((op L k).2 = 0 → (op L k).1 ≠ [])
  | [], k, _, hk => by
    unfold op
    split
    · exact ⟨good_nil, by simp; omega, by simp; omega⟩
    · exact ⟨good_nil.cons (by omega) (by omega), by simp; omega, by simp⟩
  | (o, z) :: L, k, h, hk => by
    obtain ⟨ho, hz⟩ := h.head
    unfold op
    split
    · exact ⟨h.tail, by simp; omega, by simp; omega⟩
    split
    · exact ⟨h.tail.cons ho (by omega), by simp; omega, by simp⟩
    split
    · obtain ⟨g, g1, g0⟩ := op_good L (o + 1) h.tail (by omega)
      generalize hr : op L (o + 1) = r at g g1 g0
      obtain ⟨M, o2⟩ := r
      simp only at g g1 g0 ⊢
      cases o2 with
      | zero =>
        cases M with
        | nil => exact absurd rfl (g0 rfl)
        | cons p M => exact ⟨g.tail.cons g.head.1 (by have := g.head.2; omega), by omega, by simp [push]⟩
      | succ o2 => exact ⟨by simpa [push] using g.cons (by omega) (by omega), by omega, by simp [push]⟩
    split
    · exact ⟨h.tail.cons (by omega) (by omega), by simp; omega, by simp⟩
    split
    · exact ⟨h.tail.cons (by omega) (by omega), by simp; omega, by simp⟩
    · exact ⟨(h.tail.cons ho (by omega)).cons (by omega) (by omega), by simp; omega, by simp⟩

/-! ## The sweep at a block -/

/-- Leftward through a block, F and A by turns: `(01)^n`. -/
theorem fa_run (n : Nat) (X R : Tape) :
    steps (2 * n) ⟨ones (2 * n) X, cons true R, .F⟩ = some ⟨X, cons true (rep n [false, true] R), .F⟩ := by
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .F⟩
      = some ⟨L, app [true] (app [false, true] R), .F⟩ := fun _ _ => rfl
  have h0 := cross_l trans c0 n X R
  rw [ones_two] at h0
  exact steps_congr trans (a := n * 2) (by omega) h0

/-- Rightward, C, D, F and B turn `(01)^n` back into ones, 10 steps a pair. -/
theorem c_zigzag (n : Nat) (X R : Tape) :
    Rch ⟨X, cons true (rep n [false, true] R), .C⟩ ⟨ones (2 * n) X, cons true R, .C⟩ := by
  induction n generalizing X with
  | zero => exact Rch.refl _
  | succ n ih =>
    have h : Rch ⟨X, cons true (rep (n + 1) [false, true] R), .C⟩
        ⟨cons true (cons true X), cons true (rep n [false, true] R), .C⟩ := ⟨10, rfl⟩
    refine h.trans ?_
    have := ih (cons true (cons true X))
    rwa [ones_cons, ones_cons] at this

/-- The visit of a block: from F on its last cell but one to C on the same cell, any tape on the right. -/
def Visit (L : Blocks) (k : Nat) (L' : Blocks) (k' : Nat) : Prop :=
  ∀ R : Tape, Rch ⟨ones (k - 2) (enc L), cons true R, .F⟩ ⟨ones k' (enc L'), cons true R, .C⟩

/-- An even block, on a gap: three ones in place of a zero. -/
theorem visit_even (n : Nat) (X R : Tape) :
    Rch ⟨ones (2 * n + 2) (cons false X), cons true R, .F⟩ ⟨ones (2 * n + 3) X, cons true R, .C⟩ := by
  refine Rch.trans ⟨_, fa_run (n + 1) (cons false X) R⟩ ?_
  have h : Rch ⟨cons false X, cons true (rep (n + 1) [false, true] R), .F⟩
      ⟨cons true (cons true (cons true X)), cons true (rep n [false, true] R), .C⟩ := ⟨4, rfl⟩
  refine h.trans ?_
  have := c_zigzag n (cons true (cons true (cons true X))) R
  rwa [ones_cons, ones_cons, ones_cons] at this

/-- An odd block, up to its gap. -/
theorem visit_odd (n : Nat) (X R : Tape) :
    Rch ⟨ones (2 * n + 1) (cons false X), cons true R, .F⟩
      ⟨X, cons false (cons false (cons true (rep n [false, true] R))), .F⟩ := by
  have e : ones (2 * n + 1) (cons false X) = ones (2 * n) (cons true (cons false X)) := (ones_cons _ _).symm
  rw [e]
  exact Rch.trans ⟨_, fa_run n (cons true (cons false X)) R⟩ ⟨2, rfl⟩

theorem ones_pred {o : Nat} (h : 1 ≤ o) (X : Tape) : ones o X = cons true (ones (o - 1) X) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 1 + m = m + 1 by omega]; rfl

/-- **One sweep at a block of length `k >= 3`, for every list and every tape on the right.** -/
theorem visit_op : ∀ (L : Blocks) (k : Nat), Good L → 3 ≤ k → Visit L k (op L k).1 (op L k).2
  | [], k, _, hk => by
    intro R
    unfold op
    split
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 4 := ⟨k / 2 - 2, by omega⟩
      have := visit_even n blank R
      rwa [cons_false_blank] at this
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 3 := ⟨k / 2 - 1, by omega⟩
      have h := visit_odd n blank R
      rw [cons_false_blank] at h
      refine Rch.trans h ?_
      have h1 : Rch ⟨cons false (cons false (cons false (cons false blank))),
          cons false (cons false (cons true (rep n [false, true] R))), .F⟩
          ⟨enc [(2, 3)], cons true (rep n [false, true] R), .C⟩ := by
        have : enc [(2, 3)] = zeros 3 (cons true (cons true (cons false blank))) := by rw [cons_false_blank]; rfl
        rw [this]; exact ⟨16, rfl⟩
      rw [cons_false_blank, cons_false_blank, cons_false_blank, cons_false_blank] at h1
      exact h1.trans (c_zigzag n _ R)
  | (o, z) :: L, k, hg, hk => by
    obtain ⟨ho, hz⟩ := hg.head
    intro R
    have ez : enc ((o, z) :: L) = cons false (zeros (z - 1) (ones o (enc L))) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hz
      rw [show 1 + m = m + 1 by omega]; rfl
    by_cases he : k % 2 = 0
    · -- even: the gap loses a cell, and the block joins the next one when the gap was 1
      obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 4 := ⟨k / 2 - 2, by omega⟩
      have h := visit_even n (zeros (z - 1) (ones o (enc L))) R
      rw [ez]
      rw [op_cons]
      by_cases z1 : z = 1
      · subst z
        have e : ones (2 * n + 3) (zeros (1 - 1) (ones o (enc L))) = ones (2 * n + 4 + o - 1) (enc L) := by
          show ones _ (ones _ _) = _
          rw [ones_add]; congr 1; omega
        rw [e] at h; exact h
      · rw [ite_eq_right z1, ite_eq_left he]; exact h
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 3 := ⟨k / 2 - 1, by omega⟩
      rw [ez]
      refine Rch.trans (visit_odd n _ R) ?_
      rw [op_cons]
      by_cases z1 : z = 1
      · subst z
        have h1 : Rch ⟨cons true (ones (o - 1) (enc L)), cons false (cons false (cons true (rep n [false, true] R))), .F⟩
            ⟨cons true (cons true (cons true (ones (o - 1) (enc L)))), cons true (rep n [false, true] R), .C⟩ := ⟨8, rfl⟩
        rw [← ones_pred (by omega)] at h1
        refine h1.trans ?_
        have h2 := c_zigzag n (cons true (cons true (ones o (enc L)))) R
        have e : ones (2 * n) (cons true (cons true (ones o (enc L)))) = ones (2 * n + 3 + o - 1) (enc L) := by
          rw [ones_cons, ones_cons, ones_add]
          show ones (2 * n + o + 2) (enc L) = _
          congr 1; omega
        rwa [e] at h2
      rw [ite_eq_right z1, ite_eq_right he]
      by_cases z2 : z = 2
      · -- the carry
        subst z
        obtain ⟨g, g1, g0⟩ := op_good L (o + 1) hg.tail (by omega)
        have ih := visit_op L (o + 1) hg.tail (by omega) (cons true (cons true (cons true (cons true (rep n [false, true] R)))))
        generalize hr : op L (o + 1) = r at g g1 g0 ih
        obtain ⟨M, o2⟩ := r
        simp only at g g1 g0 ih ⊢
        have h1 : Rch ⟨cons false (cons true (ones (o - 1) (enc L))),
            cons false (cons false (cons true (rep n [false, true] R))), .F⟩
            ⟨ones (o - 1) (enc L), cons true (cons true (cons true (cons true (cons true (rep n [false, true] R))))), .F⟩ :=
          ⟨6, rfl⟩
        rw [← ones_pred (by omega)] at h1
        have e1 : o + 1 - 2 = o - 1 := by omega
        rw [e1] at ih
        have h2 : Rch ⟨ones o2 (enc M), cons true (cons true (cons true (cons true (cons true (rep n [false, true] R))))), .C⟩
            ⟨zeros 4 (ones o2 (enc M)), cons true (rep n [false, true] R), .C⟩ := ⟨4, rfl⟩
        have e2 : zeros 4 (ones o2 (enc M)) = enc (push M o2) := by
          cases o2 with
          | succ o2 => cases M <;> rfl
          | zero =>
            cases M with
            | nil => exact absurd rfl (g0 rfl)
            | cons p M =>
              obtain ⟨a, b⟩ := p
              show zeros 4 (zeros b (ones a (enc M))) = zeros (b + 4) (ones a (enc M))
              rw [zeros_add, Nat.add_comm]
        rw [e2] at h2
        exact (h1.trans (ih.trans h2)).trans (c_zigzag n _ R)
      rw [ite_eq_right z2]
      by_cases z3 : z = 3
      · subst z
        have h1 : Rch ⟨cons false (cons false (cons true (ones (o - 1) (enc L)))),
            cons false (cons false (cons true (rep n [false, true] R))), .F⟩
            ⟨cons false (cons false (cons false (cons true (cons true (ones (o - 1) (enc L)))))),
              cons true (rep n [false, true] R), .C⟩ := ⟨12, rfl⟩
        rw [← ones_pred (by omega)] at h1
        exact h1.trans (c_zigzag n _ R)
      rw [ite_eq_right z3]
      by_cases z4 : z = 4
      · subst z
        have h1 : Rch ⟨cons false (cons false (cons false (cons true (ones (o - 1) (enc L))))),
            cons false (cons false (cons true (rep n [false, true] R))), .F⟩
            ⟨cons false (cons false (cons false (cons true (cons true (cons true (ones (o - 1) (enc L))))))),
              cons true (rep n [false, true] R), .C⟩ := ⟨16, rfl⟩
        rw [← ones_pred (by omega)] at h1
        exact h1.trans (c_zigzag n _ R)
      · rw [ite_eq_right z4]
        obtain ⟨m, rfl⟩ : ∃ m, z = m + 5 := ⟨z - 5, by omega⟩
        have h1 : Rch ⟨cons false (cons false (cons false (cons false (zeros m (ones o (enc L)))))),
            cons false (cons false (cons true (rep n [false, true] R))), .F⟩
            ⟨cons false (cons false (cons false (cons true (cons true (cons false (zeros m (ones o (enc L)))))))),
              cons true (rep n [false, true] R), .C⟩ := ⟨16, rfl⟩
        exact h1.trans (c_zigzag n _ R)

/-! ## Samples -/

/-- A sample: the list, the long block, and the zeros on its right (at least 1). -/
structure S where
  L : Blocks
  K : Nat
  Z : Nat

/-- Its tape, C on the last zero. -/
def S.cfg (s : S) : Config := ⟨zeros (s.Z - 1) (ones s.K (enc s.L)), blank, .C⟩

/-- D and E fill the zeros; F is on the last cell but one of the long block. -/
theorem fill (i : Nat) (X : Tape) :
    Rch1 ⟨zeros (2 * i) (cons true (cons true X)), blank, .C⟩ ⟨X, cons true (ones (2 * i + 3) blank), .F⟩ := by
  have h1 : Rch1 ⟨zeros (2 * i) (cons true (cons true X)), blank, .C⟩
      ⟨cons false (zeros (2 * i) (cons true (cons true X))), blank, .D⟩ := ⟨0, rfl⟩
  have h2 : steps (2 * i) ⟨rep i [false, false] (cons false (cons true (cons true X))), cons false blank, .D⟩
      = some ⟨cons false (cons true (cons true X)), cons false (rep i [true, true] blank), .D⟩ := d_run i _ _
  rw [zeros_two, zeros_cons, cons_false_blank, ones_two] at h2
  have h3 : Rch ⟨cons false (cons true (cons true X)), cons false (ones (2 * i) blank), .D⟩
      ⟨X, cons true (cons true (cons true (cons true (ones (2 * i) blank)))), .F⟩ := ⟨3, rfl⟩
  exact h1.trans (Rch.trans ⟨_, h2⟩ h3)

theorem c_ones (n : Nat) (X R : Tape) : Rch ⟨X, ones n R, .C⟩ ⟨zeros n X, R, .C⟩ := by
  induction n generalizing X with
  | zero => exact Rch.refl _
  | succ n ih =>
    have h : Rch ⟨X, ones (n + 1) R, .C⟩ ⟨cons false X, ones n R, .C⟩ := ⟨1, rfl⟩
    refine h.trans ?_
    have := ih (cons false X)
    rwa [zeros_cons] at this

theorem b_ones (n : Nat) (X R : Tape) : Rch ⟨X, ones n R, .B⟩ ⟨ones n X, R, .B⟩ := by
  induction n generalizing X with
  | zero => exact Rch.refl _
  | succ n ih =>
    have h : Rch ⟨X, ones (n + 1) R, .B⟩ ⟨cons true X, ones n R, .B⟩ := ⟨1, rfl⟩
    refine h.trans ?_
    have := ih (cons true X)
    rwa [ones_cons] at this

theorem ones_pred2 {k : Nat} (h : 2 ≤ k) (X : Tape) : ones k X = cons true (cons true (ones (k - 2) X)) := by
  rw [ones_pred (by omega), ones_pred (by omega)]; rfl

/-- **One sweep of the machine is `op`**, for every list, every block `K >= 3` and every odd number of zeros. -/
theorem sweep_op (L : Blocks) (K i : Nat) (hg : Good L) (hK : 3 ≤ K) :
    Rch1 (S.cfg ⟨L, K, 2 * i + 1⟩) (S.cfg ⟨(op L K).1, (op L K).2, 2 * i + 5⟩) := by
  have h1 := fill i (ones (K - 2) (enc L))
  rw [← ones_pred2 (by omega)] at h1
  exact h1.trans ((visit_op L K hg hK _).trans (c_ones (2 * i + 4) _ blank))

/-- The gap next to the long block loses a cell when a new long block forms. -/
def eat : Blocks → Nat → Blocks × Nat
  | [], k => ([], k)
  | (o, z) :: L, k => if z = 1 then (L, k + o) else ((o, z - 1) :: L, k)

theorem eat_cons (o z : Nat) (L : Blocks) (k : Nat) :
    eat ((o, z) :: L) k = if z = 1 then (L, k + o) else ((o, z - 1) :: L, k) := rfl

/-- **The end of a phase**: at `K = 2` the zeros become the new long block. -/
theorem sweep_two (L : Blocks) (i : Nat) (hg : Good L) :
    Rch1 (S.cfg ⟨L, 2, 2 * i + 1⟩) (S.cfg ⟨(eat L (2 * i + 6)).1, (eat L (2 * i + 6)).2, 1⟩) := by
  have key : ∀ X : Tape, Rch1 ⟨zeros (2 * i) (ones 2 (cons false X)), blank, .C⟩
      ⟨ones (2 * i + 6) X, blank, .C⟩ := by
    intro X
    have h1 := fill i (cons false X)
    have h2 : Rch ⟨cons false X, cons true (ones (2 * i + 3) blank), .F⟩
        ⟨cons true X, ones (2 * i + 4) blank, .B⟩ := ⟨2, rfl⟩
    have h3 := b_ones (2 * i + 4) (cons true X) blank
    rw [ones_cons] at h3
    have h4 : Rch ⟨cons true (ones (2 * i + 4) X), blank, .B⟩ ⟨ones (2 * i + 6) X, blank, .C⟩ := ⟨1, rfl⟩
    exact h1.trans (h2.trans (h3.trans h4))
  cases L with
  | nil => have := key blank; rw [cons_false_blank] at this; exact this
  | cons p L =>
    obtain ⟨o, z⟩ := p
    obtain ⟨m, rfl⟩ : ∃ m, z = m + 1 := ⟨z - 1, by have := hg.head.2; omega⟩
    have h := key (zeros m (ones o (enc L)))
    rw [eat_cons]
    by_cases m0 : m + 1 = 1
    · obtain rfl : m = 0 := by omega
      have e : ones (2 * i + 6) (zeros 0 (ones o (enc L))) = ones (2 * i + 6 + o) (enc L) := ones_add _ _ _
      rw [e] at h; exact h
    · rw [ite_eq_right m0]; exact h

/-- **The halt**: an even number of zeros next to a block. -/
theorem halt_even (X : Tape) (i : Nat) : Halts trans ⟨zeros (2 * i + 1) (cons true X), blank, .C⟩ := by
  have h1 : steps 1 ⟨zeros (2 * i + 1) (cons true X), blank, .C⟩
      = some ⟨zeros (2 * i + 2) (cons true X), blank, .D⟩ := rfl
  have h2 := d_run (i + 1) (cons true X) blank
  rw [cons_false_blank, zeros_two, ones_two] at h2
  have h3 : steps 1 ⟨cons true X, cons false (ones (2 * (i + 1)) blank), .D⟩
      = some ⟨X, cons true (cons true (ones (2 * (i + 1)) blank)), .E⟩ := rfl
  exact ⟨_, _, steps_seq trans h1 (steps_seq trans h2 h3), rfl⟩

/-! ## The program -/

/-- One round at a long block `K >= 2`; `none` is a halt. -/
def core (s : S) : Option S :=
  if s.Z % 2 = 0 then none
  else if s.K = 2 then some ⟨(eat s.L (s.Z + 5)).1, (eat s.L (s.Z + 5)).2, 1⟩
  else some ⟨(op s.L s.K).1, (op s.L s.K).2, s.Z + 4⟩

/-- A long block that is used up hands over to the next block; its gap joins the zeros. -/
def norm : S → S
  | ⟨(o, z) :: L, 0, Z⟩ => ⟨L, o, Z + z⟩
  | s => s

/-- One round of the program. -/
def next (s : S) : Option S := core (norm s)

/-- The lists the program meets. -/
def Ok (s : S) : Prop := Good s.L ∧ s.K ≠ 1 ∧ (s.K = 0 → s.L ≠ []) ∧ 1 ≤ s.Z

theorem norm_cfg (s : S) (h : Ok s) : (norm s).cfg = s.cfg := by
  obtain ⟨L, K, Z⟩ := s
  obtain ⟨hg, h1, h0, hz⟩ := h
  cases K with
  | succ K => cases L <;> rfl
  | zero =>
    cases L with
    | nil => rfl
    | cons p L =>
      obtain ⟨o, z⟩ := p
      show Cfg.mk (zeros (Z + z - 1) (ones o (enc L))) blank St.C = ⟨zeros (Z - 1) (zeros z (ones o (enc L))), blank, .C⟩
      rw [zeros_add]; congr 2
      simp only at hz; omega

theorem norm_ok (s : S) (h : Ok s) : Good (norm s).L ∧ 2 ≤ (norm s).K ∧ 1 ≤ (norm s).Z := by
  obtain ⟨L, K, Z⟩ := s
  obtain ⟨hg, h1, h0, hz⟩ := h
  simp only at hg h1 h0 hz
  cases K with
  | succ K => cases L <;> exact ⟨hg, by show 2 ≤ K + 1; omega, hz⟩
  | zero =>
    cases L with
    | nil => exact absurd rfl (h0 rfl)
    | cons p L => exact ⟨hg.tail, hg.head.1, by show 1 ≤ Z + p.2; omega⟩

theorem eat_ok (L : Blocks) (k : Nat) (hg : Good L) (hk : 2 ≤ k) : Good (eat L k).1 ∧ 2 ≤ (eat L k).2 := by
  cases L with
  | nil => exact ⟨good_nil, hk⟩
  | cons p L =>
    obtain ⟨o, z⟩ := p
    rw [eat_cons]
    by_cases z1 : z = 1
    · rw [ite_eq_left z1]; exact ⟨hg.tail, by simp only; omega⟩
    · rw [ite_eq_right z1]; exact ⟨hg.tail.cons hg.head.1 (by have := hg.head.2; omega), hk⟩

theorem next_ok {s t : S} (h : Ok s) (hn : next s = some t) : Ok t := by
  obtain ⟨g, k, z⟩ := norm_ok s h
  unfold next core at hn
  split at hn
  · cases hn
  split at hn
  · cases hn
    obtain ⟨a, b⟩ := eat_ok (norm s).L ((norm s).Z + 5) g (by omega)
    exact ⟨a, by show (eat _ _).2 ≠ 1; omega, by intro h; simp only at h; omega, by show 1 ≤ 1; omega⟩
  · cases hn
    obtain ⟨a, b, c⟩ := op_good (norm s).L (norm s).K g (by omega)
    exact ⟨a, b, c, by show 1 ≤ (norm s).Z + 4; omega⟩

/-- **One round of the program is a run of the machine.** -/
theorem next_run {s t : S} (h : Ok s) (hn : next s = some t) : Rch1 s.cfg t.cfg := by
  obtain ⟨g, k, z⟩ := norm_ok s h
  rw [← norm_cfg s h]
  unfold next core at hn
  generalize norm s = u at *
  obtain ⟨L, K, Z⟩ := u
  simp only at *
  split at hn
  · cases hn
  obtain ⟨i, rfl⟩ : ∃ i, Z = 2 * i + 1 := ⟨Z / 2, by omega⟩
  split at hn
  · subst K; cases hn; exact sweep_two L i g
  · cases hn; exact sweep_op L K i g (by omega)

/-- Where the program stops the machine halts. -/
theorem next_halt {s : S} (h : Ok s) (hn : next s = none) : Halts trans s.cfg := by
  obtain ⟨g, k, z⟩ := norm_ok s h
  rw [← norm_cfg s h]
  unfold next core at hn
  generalize norm s = u at *
  obtain ⟨L, K, Z⟩ := u
  simp only at *
  split at hn
  · obtain ⟨i, rfl⟩ : ∃ i, Z = 2 * i + 2 := ⟨Z / 2 - 1, by omega⟩
    have := halt_even (ones (K - 1) (enc L)) i
    rw [← ones_pred (by omega)] at this
    exact this
  · split at hn <;> cases hn

/-- `n` rounds. -/
def iter : Nat → S → Option S
  | 0, s => some s
  | n + 1, s => (next s).bind (iter n)

/-- The first sample from blank tape: `1^2 0`, after 2 steps. -/
def start : S := ⟨[], 2, 1⟩

theorem start_ok : Ok start := ⟨good_nil, by decide, by decide, by decide⟩

theorem start_run : steps 2 init = some start.cfg := by
  have : init = ⟨blank, cons false (cons false blank), .A⟩ := by
    rw [cons_false_blank, cons_false_blank]; rfl
  rw [this]; rfl

theorem halts_back {a : Nat} {c c' : Config} (h : steps a c = some c') (hh : Halts trans c') : Halts trans c := by
  obtain ⟨n, d, h1, h2⟩ := hh
  exact ⟨a + n, d, steps_seq trans h h1, h2⟩

/-- **Halts iff the program stops**, from any sample. -/
theorem halts_iff (s : S) (h : Ok s) : Halts trans s.cfg ↔ ∃ n, iter n s = none := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hno => ?_
    have hs : ∀ n, ∃ t, iter n s = some t := by
      intro n
      cases e : iter n s with
      | none => exact absurd ⟨n, e⟩ hno
      | some t => exact ⟨t, rfl⟩
    have hr : ∀ n (u : S), Ok u → (∃ t, iter n u = some t) → ∃ m c, n ≤ m ∧ steps m u.cfg = some c := by
      intro n
      induction n with
      | zero => intro u _ _; exact ⟨0, _, Nat.le_refl _, rfl⟩
      | succ n ih =>
        intro u hu ⟨t, ht⟩
        show ∃ m c, _
        unfold iter at ht
        cases e : next u with
        | none => rw [e] at ht; cases ht
        | some v =>
          rw [e] at ht
          obtain ⟨a, ha⟩ := next_run hu e
          obtain ⟨m, c, hm, hc⟩ := ih v (next_ok hu e) ⟨t, ht⟩
          exact ⟨a + 1 + m, c, by omega, steps_seq trans ha hc⟩
    refine not_halts_of_forall trans ?_ hh
    intro n
    obtain ⟨m, c, hm, hc⟩ := hr n s h (hs n)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact steps_le trans hc
  · intro ⟨n, hn⟩
    induction n generalizing s with
    | zero => cases hn
    | succ n ih =>
      unfold iter at hn
      cases e : next s with
      | none => exact next_halt h e
      | some t =>
        rw [e] at hn
        obtain ⟨a, ha⟩ := next_run h e
        exact halts_back ha (ih t (next_ok h e) hn)

/-- **The machine halts from blank tape if and only if the program on block lengths stops.** -/
theorem halts_iff_program : HaltsFromBlank ↔ ∃ n, iter n start = none := by
  rw [← halts_iff start start_ok]
  constructor
  · intro hh
    refine Classical.byContradiction fun hno => ?_
    refine not_halts_of_forall trans ?_ hh
    intro n
    obtain ⟨c, hc⟩ := all_steps_of_not_halts trans hno n
    have := steps_seq trans start_run hc
    exact steps_le trans (steps_congr trans (a := 2 + n) (by omega : 2 + n = n + 2) this)
  · intro hh; exact halts_back start_run hh

/-- **What a halt needs.** With an odd number of zeros the program stops only when the long block has just been used
up next to an odd gap. -/
theorem halt_only {s : S} (hz : s.Z % 2 = 1) (hn : next s = none) :
    s.K = 0 ∧ ∃ o z L, s.L = (o, z) :: L ∧ z % 2 = 1 := by
  obtain ⟨L, K, Z⟩ := s
  simp only at hz
  unfold next core at hn
  cases K with
  | succ K =>
    have e : norm ⟨L, K + 1, Z⟩ = ⟨L, K + 1, Z⟩ := by cases L <;> rfl
    rw [e] at hn
    split at hn
    · simp only at *; omega
    · split at hn <;> cases hn
  | zero =>
    cases L with
    | nil => rw [show norm ⟨[], 0, Z⟩ = ⟨[], 0, Z⟩ from rfl] at hn; split at hn
             · simp only at *; omega
             · split at hn <;> cases hn
    | cons p L =>
      obtain ⟨o, z⟩ := p
      refine ⟨rfl, o, z, L, rfl, ?_⟩
      rw [show norm ⟨(o, z) :: L, 0, Z⟩ = ⟨L, o, Z + z⟩ from rfl] at hn
      split at hn
      · simp only at *; omega
      · split at hn <;> cases hn

/-- The number of zeros stays odd until the halt. -/
theorem odd_kept {s t : S} (hn : next s = some t) : t.Z % 2 = 1 := by
  unfold next core at hn
  split at hn
  · cases hn
  · split at hn <;> cases hn
    · rfl
    · show ((norm s).Z + 4) % 2 = 1; omega

/-- A phase start of the same look as the real ones (blocks of at least 2 with gaps 3, the last gap 2) from which the
machine halts, in the third phase: `1^9 0^3 1^4 0^3 1^2 0^3 1^2 0^2 1^30 0`.  So no property of single blocks and gaps
keeps the machine from halting. -/
theorem example_halts : Halts trans (S.cfg ⟨[(2, 2), (2, 3), (4, 3), (9, 3)], 30, 1⟩) := by
  refine (halts_iff _ ⟨?_, by decide, by decide, by decide⟩).2 ⟨129, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

end H116372
