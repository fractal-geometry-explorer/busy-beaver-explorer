import Touching
import Nine

/-!
# Four ordinary defects next to the pair are enough for a halt

A halt needs four heads in the turning phase, one after the other, at the pair `00 1 00` (`Touching.lean`).  Can the row to the
left of the pair keep that from happening?  Not by the rules of the row: here is a row of four single defects, `0000`, `00`,
`00`, `0000`, which sends the four heads all by itself.  The head never
goes past the leftmost of the four, so it does not matter what stands further left, nor what stands behind the pair.  The gaps
can be as long as one likes (`four_send_four`): the four defects and the pair need not be near each other.

The proof follows the head with gaps `c + 4 k` for unknown `k` (`Gap`, `sym`): crossing `4 k` cells of ground changes neither
the phase nor the colour (`cross_right`, `cross_left`).
-/

namespace Core

open TM Ground Nine

/-! ## Crossing four cells of ground, any number of times -/

theorem four_right (p v : Bool) (ls rs : List (Nat × Nat)) (m n : Nat) :
    run 4 (Gas.mk true p v m ls (n + 4) rs).cfg = some (Gas.mk true p v (m + 4) ls n rs).cfg := by
  cases p <;> cases v <;> rfl

theorem four_left (p v : Bool) (ls rs : List (Nat × Nat)) (m n : Nat) :
    run 4 (Gas.mk false p v (m + 4) ls n rs).cfg = some (Gas.mk false p v m ls (n + 4) rs).cfg := by
  cases v <;> rfl

theorem cross_right (p v : Bool) (ls rs : List (Nat × Nat)) (n : Nat) : ∀ (k m : Nat),
    run (4 * k) (Gas.mk true p v m ls (n + 4 * k) rs).cfg = some (Gas.mk true p v (m + 4 * k) ls n rs).cfg := by
  intro k
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    have h := run_seq (four_right p v ls rs m (n + 4 * k)) (ih (m + 4))
    rw [show 4 + 4 * k = 4 * (k + 1) by omega, show m + 4 + 4 * k = m + 4 * (k + 1) by omega] at h
    exact h

theorem cross_left (p v : Bool) (ls rs : List (Nat × Nat)) (m : Nat) : ∀ (k n : Nat),
    run (4 * k) (Gas.mk false p v (m + 4 * k) ls n rs).cfg = some (Gas.mk false p v m ls (n + 4 * k) rs).cfg := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    have h := run_seq (four_left p v ls rs (m + 4 * k) n) (ih (n + 4))
    rw [show 4 + 4 * k = 4 * (k + 1) by omega, show n + 4 + 4 * k = n + 4 * (k + 1) by omega] at h
    exact h

/-! ## Gaps with an unknown part -/

/-- The gap `c + 4 (ρ i + ρ j + …)` for the names `i, j, …` in `xs`. -/
structure Gap where
  c : Nat
  xs : List Nat
  deriving DecidableEq

def total (ρ : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: xs => total ρ xs + ρ i

def Gap.val (ρ : Nat → Nat) (g : Gap) : Nat := g.c + 4 * total ρ g.xs

theorem total_append (ρ : Nat → Nat) (xs ys : List Nat) : total ρ (xs ++ ys) = total ρ xs + total ρ ys := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih => simp only [List.cons_append, total, ih]; omega

/-- A row with such gaps.  What is behind the listed defects is not known. -/
structure Sym where
  right : Bool
  p : Bool
  v : Bool
  m : Gap
  ls : List (Nat × Gap)
  n : Gap
  rs : List (Nat × Gap)
  deriving DecidableEq

def vals (ρ : Nat → Nat) (T : List (Nat × Nat)) : List (Nat × Gap) → List (Nat × Nat)
  | [] => T
  | (k, g) :: l => (k, g.val ρ) :: vals ρ T l

/-- The row meant by `x`: `ρ` gives the unknown parts, `A` and `B` are the rows further left and further right. -/
def Sym.gas (ρ : Nat → Nat) (A B : List (Nat × Nat)) (x : Sym) : Gas :=
  ⟨x.right, x.p, x.v, x.m.val ρ, vals ρ A x.ls, x.n.val ρ, vals ρ B x.rs⟩

/-- One move, where the rules used here allow it. -/
def sym (x : Sym) : Option Sym :=
  match x with
  | ⟨true, p, v, m, ls, ⟨n, i :: xs⟩, rs⟩ => some ⟨true, p, v, ⟨m.c, m.xs ++ i :: xs⟩, ls, ⟨n, []⟩, rs⟩
  | ⟨true, p, v, ⟨m, ys⟩, ls, ⟨n + 1, []⟩, rs⟩ => some ⟨true, if v then !p else p, !v, ⟨m + 1, ys⟩, ls, ⟨n, []⟩, rs⟩
  | ⟨true, true, true, m, ls, ⟨0, []⟩, (k, g) :: rs⟩ => some ⟨true, false, false, ⟨0, []⟩, (k, m) :: ls, g, rs⟩
  | ⟨true, true, false, m, ls, ⟨0, []⟩, (0, g) :: rs⟩ => some ⟨true, false, true, ⟨0, []⟩, (0, m) :: ls, g, rs⟩
  | ⟨true, false, true, m, ls, ⟨0, []⟩, (0, ⟨g + 1, xs⟩) :: rs⟩ => some ⟨false, false, true, m, ls, ⟨1, []⟩, (0, ⟨g, xs⟩) :: rs⟩
  | ⟨true, false, true, m, ls, ⟨0, []⟩, (0, ⟨0, []⟩) :: (0, g) :: rs⟩ => some ⟨false, false, true, m, ls, ⟨1, []⟩, (1, g) :: rs⟩
  | ⟨true, false, true, m, ls, ⟨0, []⟩, (k + 2, g) :: rs⟩ => some ⟨false, false, true, m, ls, ⟨2, []⟩, (k, g) :: rs⟩
  | ⟨true, false, false, ⟨m + 1, ys⟩, ls, ⟨0, []⟩, (0, ⟨g + 1, xs⟩) :: rs⟩ =>
      some ⟨false, false, true, ⟨m, ys⟩, ls, ⟨0, []⟩, (2, ⟨g, xs⟩) :: rs⟩
  | ⟨false, p, v, ⟨m, i :: xs⟩, ls, n, rs⟩ => some ⟨false, p, v, ⟨m, []⟩, ls, ⟨n.c, n.xs ++ i :: xs⟩, rs⟩
  | ⟨false, p, v, ⟨m + 1, []⟩, ls, ⟨n, ys⟩, rs⟩ => some ⟨false, p, !v, ⟨m, []⟩, ls, ⟨n + 1, ys⟩, rs⟩
  | ⟨false, false, true, ⟨0, []⟩, (0, ⟨g + 1, xs⟩) :: ls, ⟨n, ys⟩, rs⟩ =>
      some ⟨false, false, true, ⟨g, xs⟩, ls, ⟨0, []⟩, (0, ⟨n + 1, ys⟩) :: rs⟩
  | ⟨false, false, false, ⟨0, []⟩, (0, ⟨g + 1, xs⟩) :: ls, n, rs⟩ => some ⟨true, false, false, ⟨1, []⟩, (0, ⟨g, xs⟩) :: ls, n, rs⟩
  | ⟨false, false, false, ⟨0, []⟩, (k + 2, g) :: ls, n, rs⟩ => some ⟨true, false, false, ⟨2, []⟩, (k, g) :: ls, n, rs⟩
  | _ => none

theorem val_append (ρ : Nat → Nat) (c : Nat) (ys xs : List Nat) :
    Gap.val ρ ⟨c, ys ++ xs⟩ = Gap.val ρ ⟨c, ys⟩ + 4 * total ρ xs := by
  simp only [Gap.val, total_append]; omega

theorem val_succ (ρ : Nat → Nat) (c : Nat) (xs : List Nat) : Gap.val ρ ⟨c + 1, xs⟩ = Gap.val ρ ⟨c, xs⟩ + 1 := by
  simp only [Gap.val]; omega

theorem val_nil (ρ : Nat → Nat) (c : Nat) : Gap.val ρ ⟨c, []⟩ = c := rfl

theorem sym_sound (ρ : Nat → Nat) (A B : List (Nat × Nat)) {x y : Sym} (h : sym x = some y) :
    ∃ k, run k (x.gas ρ A B).cfg = some (y.gas ρ A B).cfg := by
  unfold sym at h
  split at h <;> first | cases h | skip
  all_goals simp only [Sym.gas, vals, val_append, val_succ, val_nil]
  · exact ⟨_, cross_right _ _ _ _ _ _ _⟩
  · exact ⟨_, go_right _ _ _ _ _ _⟩
  · exact ⟨_, pass_run _ _ _ _ _⟩
  · exact ⟨_, pass_00 _ _ _ _⟩
  · exact ⟨_, turn_11 _ _ _ _⟩
  · exact ⟨_, twin3 _ _ _ _⟩
  · exact ⟨_, turn_run _ _ _ _ _⟩
  · exact ⟨_, turn_00 _ _ _ _⟩
  · exact ⟨_, cross_left _ _ _ _ _ _ _⟩
  · exact ⟨_, go_left _ _ _ _ _ _⟩
  · exact ⟨_, back_11 _ _ _ _⟩
  · exact ⟨_, back_00 _ _ _ _⟩
  · exact ⟨_, back_run _ _ _ _ _⟩

def syms : Nat → Sym → Option Sym
  | 0, x => some x
  | n + 1, x => match sym x with
    | none => none
    | some y => syms n y

theorem syms_sound (ρ : Nat → Nat) (A B : List (Nat × Nat)) : ∀ (n : Nat) {x y : Sym}, syms n x = some y →
    ∃ k, run k (x.gas ρ A B).cfg = some (y.gas ρ A B).cfg := by
  intro n
  induction n with
  | zero => intro x y h; cases h; exact ⟨0, rfl⟩
  | succ n ih =>
    intro x y h
    simp only [syms] at h
    cases hx : sym x with
    | none => simp only [hx] at h; cases h
    | some z =>
      simp only [hx] at h
      obtain ⟨k, hk⟩ := sym_sound ρ A B hx
      obtain ⟨l, hl⟩ := ih h
      exact ⟨k + l, run_seq hk hl⟩

/-! ## The row -/

/-- The head has just made the pair and leaves it to the left.  From there leftwards: ground, `0000`, ground, `00`, ground, `00`,
ground, `0000`, at least one cell of ground, anything (`A`).  Behind the pair: at least one cell of ground, anything (`B`). -/
def senders (i j k l g h : Nat) (A B : List (Nat × Nat)) : Gas :=
  ⟨false, false, true, 3 + 4 * i, (2, 3 + 4 * j) :: (0, 3 + 4 * k) :: (0, 5 + 4 * l) :: (2, g + 1) :: A, 1, (0, 1) :: (0, h + 1) :: B⟩

def row (a b : Nat) : Sym :=
  ⟨false, false, true, ⟨3, [0]⟩, [(2, ⟨3, [1]⟩), (0, ⟨3, [2]⟩), (0, ⟨5, [3]⟩), (2, ⟨a + 1, [4]⟩)], ⟨1, []⟩,
    [(0, ⟨1, []⟩), (0, ⟨b + 1, [5]⟩)]⟩

/-- What is left when the fourth head has come to the pair. -/
def fourth (a b : Nat) : Sym :=
  ⟨true, false, false, ⟨8, [0]⟩, [(0, ⟨8, [1]⟩), (0, ⟨2, [2]⟩), (0, ⟨4, [3]⟩), (0, ⟨a, [4]⟩)], ⟨0, []⟩, [(1, ⟨b + 1, [5]⟩)]⟩

theorem row_goes : ∀ a < 4, ∀ b < 4, syms 177 (row a b) = some (fourth a b) := by decide

/-- **Four single defects send all four heads**: the core comes to `c> 0 0 1` from this row, for gaps of any length and
whatever stands further left and behind the pair. -/
theorem four_send_four (i j k l g h : Nat) (A B : List (Nat × Nat)) : Hits (senders i j k l g h A B).cfg := by
  let ρ : Nat → Nat := fun n => match n with
    | 0 => i | 1 => j | 2 => k | 3 => l | 4 => g / 4 | _ => h / 4
  obtain ⟨n, hn⟩ := syms_sound ρ A B 177 (row_goes (g % 4) (Nat.mod_lt _ (by omega)) (h % 4) (Nat.mod_lt _ (by omega)))
  have e : (row (g % 4) (h % 4)).gas ρ A B = senders i j k l g h A B := by
    simp only [Sym.gas, row, senders, vals, Gap.val, total, ρ, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
    rw [show g % 4 + 1 + 4 * (g / 4) = g + 1 by omega, show h % 4 + 1 + 4 * (h / 4) = h + 1 by omega]
  rw [e] at hn
  have e2 : ((fourth (g % 4) (h % 4)).gas ρ A B) = Gas.mk true false false (8 + 4 * i)
      ((0, 8 + 4 * j) :: (0, 2 + 4 * k) :: (0, 4 + 4 * l) :: (0, g) :: A) 0 ((1, h + 1) :: B) := by
    simp only [Sym.gas, fourth, vals, Gap.val, total, ρ, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
    rw [show g % 4 + 4 * (g / 4) = g by omega, show h % 4 + 1 + 4 * (h / 4) = h + 1 by omega]
  rw [e2] at hn
  obtain ⟨z, h1, h2, h3⟩ := twin4 (8 + 4 * i) h ((0, 8 + 4 * j) :: (0, 2 + 4 * k) :: (0, 4 + 4 * l) :: (0, g) :: A) B
  exact ⟨n + 1, z, run_seq hn h1, h2, h3⟩

/-- **Every machine with the core halts from there.** -/
theorem halts_from_senders {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {e : Role → Q} {f2 : Q}
    (H : IsCore δ e f2) (i j k l g h : Nat) (A B : List (Nat × Nat)) :
    Halts δ ⟨(senders i j k l g h A B).cfg.l, (senders i j k l g h A B).cfg.r, e .a⟩ :=
  halts_of_hits δ H ⟨rfl, rfl, Or.inl rfl⟩ (four_send_four i j k l g h A B)

/-! ## The nine machines (`mir`: left and right exchanged) -/

theorem nine_halt_from_senders (i j k l g h : Nat) (A B : List (Nat × Nat)) :
    let x := (senders i j k l g h A B).cfg
    Halts H5380 ⟨x.l, x.r, .C⟩ ∧
    Halts (mir H144929) ⟨x.l, x.r, .C⟩ ∧
    Halts H78071 ⟨x.l, x.r, .D⟩ ∧
    Halts (mir H25733) ⟨x.l, x.r, .B⟩ ∧
    Halts H173888 ⟨x.l, x.r, .D⟩ ∧
    Halts H129932 ⟨x.l, x.r, .A⟩ ∧
    Halts H51276 ⟨x.l, x.r, .A⟩ ∧
    Halts H111043 ⟨x.l, x.r, .F⟩ ∧
    Halts H28668 ⟨x.l, x.r, .F⟩ :=
  ⟨halts_from_senders H5380_core i j k l g h A B,
   halts_from_senders H144929_core i j k l g h A B,
   halts_from_senders H78071_core i j k l g h A B,
   halts_from_senders H25733_core i j k l g h A B,
   halts_from_senders H173888_core i j k l g h A B,
   halts_from_senders H129932_core i j k l g h A B,
   halts_from_senders H51276_core i j k l g h A B,
   halts_from_senders H111043_core i j k l g h A B,
   halts_from_senders H28668_core i j k l g h A B⟩

#print axioms nine_halt_from_senders

end Core
