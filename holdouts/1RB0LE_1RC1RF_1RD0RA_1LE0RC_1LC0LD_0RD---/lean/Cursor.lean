import TM
import TM.ListFrame

/-!
# The cursor core for all three tables at once

The twelve machines of the group have one of three tables, up to renaming and mirroring, that differ only in what
state E does when it reads 0 (`1RB`, `1LC` or `1RD`), and they start in different states.  The lemmas here are those of
`Core.lean`, `CoreSeps.lean` and `Crossing.lean` whose runs never use that entry, with the entry left open
(`class Tab`), so that they hold for all twelve.  The names and proofs are the same as there.

A tape at the start of a round is `m | x1 | ... | xk | ...`: runs `n = (01)^n` and separators `| = 00110`, the head in
state A at the left end.  `Far.lean` runs the machines on such lists.
-/

namespace Cursor

set_option linter.unusedSectionVars false

open TM

/-- The states of the core. -/
inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- What state E does when it reads 0: the only entry in which the three tables differ. -/
class Tab where
  e0 : Bool × Dir × St

/-- The core table with that entry left open; `none` halts. -/
def trans [Tab] : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .A)
  | .C, false => some (true, .L, .A)
  | .C, true => some (false, .L, .D)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .R, .B)
  | .E, false => some Tab.e0
  | .E, true => some (true, .L, .F)
  | .F, false => some (false, .L, .A)
  | .F, true => none

variable [Tab]

abbrev steps := TM.steps trans

/-! ## Passes over runs and separators -/

/-- A reads 00 1^k 0: the ones are erased and the head turns (it now reads a 1). -/
theorem R2 (k : Nat) (L R : Tape) :
    steps (3 * k + 3) ⟨L, cons false (cons false (rep (k) [true] (cons false (R)))), .A⟩ = some ⟨rep (k) [false] (cons true (L)), cons true (cons true (R)), .A⟩ := by
  have h0 : steps 2 ⟨L, cons false (cons false (rep (k) [true] (cons false (R)))), .A⟩ = some ⟨cons true (cons true (L)), rep (k) [true] (cons false (R)), .C⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true] L, app [true] R, .C⟩ = some ⟨app [true] (app [false] L), R, .C⟩ := fun _ _ => rfl
  have h1 : steps ((k) * 3) ⟨cons true (cons true (L)), rep (k) [true] (cons false (R)), .C⟩ = some ⟨cons true (rep (k) [false] (cons true (L))), cons false (R), .C⟩ :=
    cross_r trans c1 (k) (cons true (L)) (cons false (R))
  have h2 : steps 1 ⟨cons true (rep (k) [false] (cons true (L))), cons false (R), .C⟩ = some ⟨rep (k) [false] (cons true (L)), cons true (cons true (R)), .A⟩ := rfl
  exact steps_congr trans (a := 2 + ((k) * 3 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- A reads 1 with 10 on its left: cross the pair to the left. -/
theorem L1 (L R : Tape) :
    steps (2) ⟨cons false (cons true (L)), cons true (R), .A⟩ = some ⟨L, cons true (cons true (cons false (R))), .A⟩ := by
  have h0 : steps 2 ⟨cons false (cons true (L)), cons true (R), .A⟩ = some ⟨L, cons true (cons true (cons false (R))), .A⟩ := rfl
  exact steps_congr trans (a := 2) (by omega) (h0)

/-- Left of the head 10101. -/
theorem L2 (L R : Tape) :
    steps (5) ⟨cons true (cons false (cons true (cons false (cons true (L))))), cons true (R), .A⟩ = some ⟨L, cons true (cons false (cons true (cons true (cons false (cons false (R)))))), .A⟩ := by
  have h0 : steps 5 ⟨cons true (cons false (cons true (cons false (cons true (L))))), cons true (R), .A⟩ = some ⟨L, cons true (cons false (cons true (cons true (cons false (cons false (R)))))), .A⟩ := rfl
  exact steps_congr trans (a := 5) (by omega) (h0)

/-- The right pass over a run. -/
theorem pass_run (a : Nat) (L R : Tape) :
    steps (2 * a) ⟨L, rep (a) [false, true] (R), .A⟩ = some ⟨rep (a) [false, true] (L), R, .A⟩ := by
  have c0 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [false, true] L), R, .A⟩ := fun _ _ => rfl
  have h0 : steps ((a) * 2) ⟨L, rep (a) [false, true] (R), .A⟩ = some ⟨rep (a) [false, true] (L), R, .A⟩ :=
    cross_r trans c0 (a) (L) (R)
  exact steps_congr trans (a := (a) * 2) (by omega) (h0)

/-- The right pass over a separator. -/
theorem pass_sep (L R : Tape) :
    steps (15) ⟨L, cons false (cons false (cons true (cons true (cons false (R))))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons true (L))))), R, .A⟩ := by
  have h0 : steps 15 ⟨L, cons false (cons false (cons true (cons true (cons false (R))))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons true (L))))), R, .A⟩ := rfl
  exact steps_congr trans (a := 15) (by omega) (h0)

/-- The left pass over a run. -/
theorem back_run (a : Nat) (L R : Tape) :
    steps (2 * a) ⟨rep (a) [false, true] (L), cons true (R), .A⟩ = some ⟨L, cons true (rep (a) [true, false] (R)), .A⟩ := by
  have c0 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have h0 : steps ((a) * 2) ⟨rep (a) [false, true] (L), cons true (R), .A⟩ = some ⟨L, cons true (rep (a) [true, false] (R)), .A⟩ :=
    cross_l trans c0 (a) (L) (R)
  exact steps_congr trans (a := (a) * 2) (by omega) (h0)

/-- The left pass over a separator: two pairs move from its left to its right. -/
theorem back_sep (L R : Tape) :
    steps (9) ⟨cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))), cons true (R), .A⟩ = some ⟨L, cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (R)))))))))), .A⟩ := by
  have h0 : steps 9 ⟨cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))), cons true (R), .A⟩ = some ⟨L, cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (R)))))))))), .A⟩ := rfl
  exact steps_congr trans (a := 9) (by omega) (h0)

/-- The left pass reaches the left end: the first run gains a pair and a new round starts. -/
theorem left_end (j : Nat) (R : Tape) :
    steps (2 * j + 2) ⟨rep (j) [false, true] (blank), cons true (R), .A⟩ = some ⟨blank, cons false (cons true (cons false (rep (j) [true, false] (R)))), .A⟩ := by
  have c0 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have h0 : steps ((j) * 2) ⟨rep (j) [false, true] (blank), cons true (R), .A⟩ = some ⟨blank, cons true (rep (j) [true, false] (R)), .A⟩ :=
    cross_l trans c0 (j) (blank) (R)
  have h1 : steps 2 ⟨blank, cons true (rep (j) [true, false] (R)), .A⟩ = some ⟨blank, cons false (cons true (cons false (rep (j) [true, false] (R)))), .A⟩ := rfl
  exact steps_congr trans (a := (j) * 2 + (2)) (by omega) (steps_seq trans h0 (h1))

/-- A separator and a run, on the right of the head: `00110 (01)^x`. -/
def P (x : Nat) (X : Tape) : Tape := app [false, false, true, true, false] (rep x [false, true] X)

/-- A separator after the right pass, on the left of the head (nearest cell first): `11010`. -/
def sl (L : Tape) : Tape := cons false (cons true (cons false (cons true (cons true L))))

/-- A run and the separator on its left after the right pass, on the left of the head. -/
def gR (x : Nat) (L : Tape) : Tape := rep x [false, true] (sl L)

/-- A separator, the two pairs on its left, and the rest `y` of that run, on the left of the head. -/
def B (y : Nat) (L : Tape) : Tape := sl (rep 2 [false, true] (rep y [false, true] L))

/-- What the left pass leaves on the right of the head for one block `B y`. -/
def G (y : Nat) (R : Tape) : Tape :=
  rep y [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true
    (cons false R)))))))))

/-- The same in normal form: a run `y`, a separator and two pairs. -/
def H (y : Nat) (Z : Tape) : Tape := rep y [false, true] (app [false, false, true, true, false] (rep 2 [false, true] Z))

theorem pass_P (x : Nat) (L R : Tape) : ∃ n, steps n ⟨L, P x R, .A⟩ = some ⟨gR x L, R, .A⟩ :=
  ⟨_, steps_seq trans (pass_sep L (rep x [false, true] R)) (pass_run x (sl L) R)⟩

theorem back_B (y : Nat) (L R : Tape) :
    ∃ n, steps n ⟨B y L, cons true R, .A⟩ = some ⟨L, cons true (G y R), .A⟩ :=
  ⟨_, steps_seq trans (back_sep (rep y [false, true] L) R) (back_run y L _)⟩

/-- The right pass over separators and runs. -/
theorem pass_list (ts : List Nat) (L R : Tape) :
    ∃ n, steps n ⟨L, sq P ts R, .A⟩ = some ⟨sqr gR ts L, R, .A⟩ :=
  seqR trans P gR id .A (fun x L R => pass_P x L R) ts L R

/-- The left pass over separators and runs. -/
theorem back_list (ts : List Nat) (L R : Tape) :
    ∃ n, steps n ⟨sqr B ts L, cons true R, .A⟩ = some ⟨L, cons true (sq G ts R), .A⟩ :=
  seqL' trans B G (cons true) .A (fun y L R => back_B y L R) ts L R

theorem sl_sqr (ys : List Nat) (W : Tape) : sl (sqr gR (ys.map (· + 2)) W) = sqr B ys (sl W) := by
  induction ys generalizing W with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons, sqr_cons, ih, sqr_cons]
    show sqr B ys (sl (rep (y + 2) [false, true] (sl W))) = sqr B ys (sl (rep 2 [false, true] (rep y [false, true] (sl W))))
    rw [← rep_add, Nat.add_comm 2 y]

theorem cons_G (y : Nat) (X : Tape) : cons false (G y X) = H y (cons false X) := by
  have e := rep_rotate y [false] [true, false] [false, true] rfl
    (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false X)))))))))
  simp only [app_cons, app_nil] at e
  simp only [G, H, e]; rfl

theorem cons_sqG (ys : List Nat) (X : Tape) : cons false (sq G ys X) = sq H ys (cons false X) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [sq_cons, cons_G, ih]

theorem app_sqH (ys : List Nat) (Z : Tape) :
    app [false, false, true, true, false] (rep 2 [false, true] (sq H ys Z)) =
      sq P (ys.map (· + 2)) (app [false, false, true, true, false] (rep 2 [false, true] Z)) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [sq_cons, List.map_cons, H, P]
    rw [← ih, ← rep_add, Nat.add_comm 2 y]

/-- The configuration at a round start: state A at the left end. -/
abbrev E (X : Tape) : TM.Cfg St := ⟨blank, X, .A⟩

/-- `d` is reached from `c`. -/
def Reach (c d : TM.Cfg St) : Prop := ∃ n, steps n c = some d

theorem Reach.refl (c : TM.Cfg St) : Reach c c := ⟨0, rfl⟩
theorem Reach.trans {a b c : TM.Cfg St} (h₁ : Reach a b) (h₂ : Reach b c) : Reach a c := by
  obtain ⟨n, h⟩ := h₁; obtain ⟨k, h'⟩ := h₂
  exact ⟨n + k, steps_seq Cursor.trans h h'⟩

/-- A run of `01`. -/
abbrev run (n : Nat) (X : Tape) : Tape := rep n [false, true] X

/-! ## What the head does at the cursor (`Turn a C W`): it comes back over the run `a`, which with the two pairs that
the left pass carries over then reads `W`. -/

def Turn (a : Nat) (C W : Tape) : Prop :=
  ∀ L, ∃ n Z, steps n ⟨run a L, C, .A⟩ = some ⟨L, cons true Z, .A⟩ ∧ cons false Z = W

theorem zero_rep (a : Nat) (X : Tape) : cons false (rep a [true, false] X) = run a (cons false X) :=
  rep_rotate a [false] [true, false] [false, true] rfl X

theorem turn_one (a : Nat) (R : Tape) : Turn a (cons true R) (run a (cons false R)) := fun L =>
  ⟨_, _, back_run a L R, zero_rep a R⟩

theorem turn_zero (a : Nat) (X : Tape) :
    Turn a (cons false (cons false (cons true (cons false X)))) (run (a + 2) X) := fun L =>
  ⟨_, _, steps_seq Cursor.trans (R2 1 (run a L) X) (steps_seq Cursor.trans (L1 (run a L) (cons true X))
    (back_run a L _)), by rw [zero_rep, run, run, rep_add]; rfl⟩

theorem L2_run (a : Nat) (L R : Tape) : ∃ n Z,
    steps n ⟨cons true (run (a + 2) L), cons true R, .A⟩ = some ⟨L, cons true Z, .A⟩ ∧
      cons false Z = run a (app [false, false, true, true, false] (cons false R)) := by
  refine ⟨_, _, steps_seq Cursor.trans (L2 (run a L) R) (back_run a L _), ?_⟩
  rw [zero_rep]; rfl

theorem turn_zerozero (a : Nat) (X : Tape) :
    Turn (a + 2) (cons false (cons false (cons false X))) (run a (P 1 X)) := by
  intro L
  obtain ⟨n, Z, h, e⟩ := L2_run a L (cons true X)
  exact ⟨_, Z, steps_seq Cursor.trans (R2 0 (run (a + 2) L) X) h, e⟩

/-! ## Rounds from turns -/

/-- The chain of separators and runs before the cursor. -/
abbrev Ch (xs : List Nat) (X : Tape) : Tape := sq P xs X

theorem unmap {xs : List Nat} (h : ∀ x ∈ xs, 2 ≤ x) : (xs.map (· - 2)).map (· + 2) = xs := by
  rw [List.map_map]
  calc xs.map _ = xs.map id := List.map_congr_left (fun x hx => by have := h x hx; show x - 2 + 2 = x; omega)
    _ = xs := List.map_id xs

/-- The right pass and the turn, up to the return over the chain. -/
theorem go_turn {a : Nat} {C W : Tape} (ys : List Nat) (L : Tape) (t : Turn a C W) :
    ∃ n Z, steps n ⟨L, Ch (ys.map (· + 2)) (P a C), .A⟩ = some ⟨sqr B ys (sl L), cons true Z, .A⟩ ∧
      cons false Z = W := by
  obtain ⟨n1, h1⟩ := pass_list (ys.map (· + 2)) L (P a C)
  obtain ⟨n2, h2⟩ := pass_P a (sqr gR (ys.map (· + 2)) L) C
  obtain ⟨n3, Z, h3, e⟩ := t (sl (sqr gR (ys.map (· + 2)) L))
  rw [sl_sqr] at h3
  simp only [gR, sl_sqr] at h2
  exact ⟨_, Z, steps_seq Cursor.trans h1 (steps_seq Cursor.trans h2 h3), e⟩

theorem back_chain (ys : List Nat) (W Z : Tape) (e : cons false Z = W) :
    cons false (sq G ys Z) = sq H ys W := by rw [cons_sqG, e]

theorem chain_front (ys : List Nat) (W : Tape) :
    app [false, false, true, true, false] (run 2 (sq H ys W)) = Ch (ys.map (· + 2)) (P 2 W) := app_sqH ys W

/-- A round with a first run of two or more pairs: the chain is unchanged, the first run loses a pair. -/
theorem round {a : Nat} {C W : Tape} (m : Nat) {xs : List Nat} (hx : ∀ x ∈ xs, 2 ≤ x) (t : Turn a C W) :
    Reach (E (run (m + 2) (Ch xs (P a C)))) (E (run (m + 1) (Ch xs (P 2 W)))) := by
  rw [← unmap hx]
  generalize xs.map (· - 2) = ys
  have h1 := pass_run (m + 2) blank (Ch (ys.map (· + 2)) (P a C))
  obtain ⟨n2, Z, h2, e⟩ := go_turn ys (run (m + 2) blank) t
  have e1 : sqr B ys (sl (run (m + 2) blank)) = sqr B (m :: ys) blank := by
    rw [sqr_cons]; simp only [B, run, Nat.add_comm m 2, rep_add]
  rw [e1] at h2
  obtain ⟨n3, h3⟩ := back_list (m :: ys) blank Z
  have h4 := left_end 0 (sq G (m :: ys) Z)
  simp only [rep_zero] at h4
  refine ⟨_, (steps_seq Cursor.trans h1 (steps_seq Cursor.trans h2 (steps_seq Cursor.trans h3 h4))).trans ?_⟩
  rw [back_chain (m :: ys) W Z e, sq_cons, ← chain_front]
  rfl

/-- The last round of a budget: the first run becomes empty. -/
theorem round_last {a : Nat} {C W : Tape} {xs : List Nat} (hx : ∀ x ∈ xs, 2 ≤ x) (t : Turn a C W) :
    Reach (E (run 1 (Ch xs (P a C)))) (E (Ch xs (P 2 W))) := by
  rw [← unmap hx]
  generalize xs.map (· - 2) = ys
  have h1 := pass_run 1 blank (Ch (ys.map (· + 2)) (P a C))
  obtain ⟨n2, Z, h2, e⟩ := go_turn ys (run 1 blank) t
  obtain ⟨n3, h3⟩ := back_list ys (sl (run 1 blank)) Z
  have h4 : steps 9 ⟨sl (run 1 blank), cons true (sq G ys Z), .A⟩ =
      some ⟨blank, app [false, false, true, true, false] (run 2 (cons false (sq G ys Z))), .A⟩ := rfl
  refine ⟨_, (steps_seq Cursor.trans h1 (steps_seq Cursor.trans h2 (steps_seq Cursor.trans h3 h4))).trans ?_⟩
  rw [back_chain ys W Z e, ← chain_front]

/-- A round whose cursor stands in the first run. -/
theorem round_first {m : Nat} {C W : Tape} (t : Turn m C W) : Reach (E (run m C)) (E (run 1 W)) := by
  obtain ⟨n, Z, h, e⟩ := t blank
  have h1 := pass_run m blank C
  have h4 := left_end 0 Z
  simp only [rep_zero] at h4
  refine ⟨_, (steps_seq Cursor.trans h1 (steps_seq Cursor.trans h h4)).trans ?_⟩
  rw [← e]; rfl

theorem P_two (a : Nat) (X : Tape) : P 2 (run a X) = P (a + 2) X := by
  simp only [P, run, Nat.add_comm a 2, rep_add]
theorem run_run (a b : Nat) (X : Tape) : run a (run b X) = run (a + b) X := (rep_add a b _ X).symm

/-! ## Walking and crossing -/

section
variable {xs : List Nat} (hx : ∀ x ∈ xs, 2 ≤ x)
include hx

/-- Cursor 1. -/
theorem r_one (m a : Nat) (R : Tape) :
    Reach (E (run (m + 2) (Ch xs (P a (cons true R))))) (E (run (m + 1) (Ch xs (P (a + 2) (cons false R))))) := by
  rw [← P_two]; exact round m hx (turn_one a R)

/-- Cursor 0, at least one pair before the end of its run. -/
theorem r_zero (m a : Nat) (X : Tape) :
    Reach (E (run (m + 2) (Ch xs (P a (cons false (cons false (cons true (cons false X))))))))
      (E (run (m + 1) (Ch xs (P (a + 4) X)))) := by
  rw [show a + 4 = (a + 2) + 2 from rfl, ← P_two]; exact round m hx (turn_zero a X)

/-- Cursor 0 or 00 at a separator or at the end of its run: a new run starts. -/
theorem r_zerozero (m a : Nat) (X : Tape) :
    Reach (E (run (m + 2) (Ch xs (P (a + 2) (cons false (cons false (cons false X)))))))
      (E (run (m + 1) (Ch xs (P (a + 2) (P 1 X))))) := by
  have h := round m hx (turn_zerozero a X)
  rw [P_two] at h; exact h

/-- `j` double rounds:  `a "0" 2j+e  ->  a+6j "0" e`. -/
theorem walk (j : Nat) : ∀ (m a e : Nat) (X : Tape),
    Reach (E (run (m + 1 + 2 * j) (Ch xs (P a (cons false (run (2 * j + e) X))))))
      (E (run (m + 1) (Ch xs (P (a + 6 * j) (cons false (run e X)))))) := by
  induction j with
  | zero => intro m a e X; simpa using Reach.refl _
  | succ j ih =>
    intro m a e X
    have e1 : m + 1 + 2 * (j + 1) = (m + 2 * j + 1) + 2 := by omega
    have e2 : 2 * (j + 1) + e = (2 * j + e) + 2 := by omega
    have h1 := r_zero hx (m + 2 * j + 1) a (cons true (run (2 * j + e) X))
    have h2 := r_one hx (m + 2 * j) (a + 4) (run (2 * j + e) X)
    have h3 := ih m (a + 6) e X
    rw [e1, e2, show a + 6 * (j + 1) = a + 6 + 6 * j by omega]
    refine Reach.trans h1 (Reach.trans h2 ?_)
    rw [show m + 2 * j + 1 = m + 1 + 2 * j by omega]
    exact h3

/-- The end of a run, after an even rest. -/
theorem end_even (m a k : Nat) (T : Tape) :
    Reach (E (run (m + 2) (Ch xs (P (a + 2) (cons false (P k T))))))
      (E (run (m + 1) (Ch xs (P (a + 2) (P 1 (app [true, true, false] (run k T))))))) :=
  r_zerozero hx m a (app [true, true, false] (run k T))

/-- The end of a run, after an odd rest: the cursor takes one pair of the next run with it. -/
theorem end_odd (m a k : Nat) (T : Tape) :
    Reach (E (run (m + 4) (Ch xs (P a (cons false (run 1 (P (k + 1) T)))))))
      (E (run (m + 1) (Ch xs (P (a + 7) (P 1 (cons true (run k T))))))) := by
  have h1 := r_zero hx (m + 2) a (app [false, true, true, false] (run (k + 1) T))
  have h2 := r_one hx (m + 1) (a + 5) (cons false (run (k + 1) T))
  have h3 := r_zerozero hx m (a + 5) (cons true (run k T))
  refine Reach.trans h1 (Reach.trans ?_ h3)
  have e : P (a + 4) (app [false, true, true, false] (run (k + 1) T)) =
      P (a + 5) (cons true (cons false (run (k + 1) T))) := by
    simp only [P, show a + 5 = (a + 4) + 1 from rfl, rep_add (a + 4) 1]; rfl
  rw [e]; exact h2
end

/-- The two ways a cursor enters a run. -/
inductive Mode | A | B
  deriving DecidableEq, Repr

/-- A cursor that has just entered a run of length `n` (followed by `T`): `| 1 "1" n-1` or `| 1 "110" n`. -/
def ent : Mode → Nat → Tape → Tape
  | .A, n, T => P 1 (cons true (run (n - 1) T))
  | .B, n, T => P 1 (app [true, true, false] (run n T))

/-- What becomes of a run of length `n`: the new run, the mode in which the next one is entered, the rounds spent. -/
def crossing : Mode → Nat → Nat × Mode × Nat
  | .A, n => if n % 2 = 1 then (3 * n, .B, n + 1) else (3 * n + 4, .A, n + 2)
  | .B, n => if n % 2 = 1 then (3 * n + 8, .A, n + 3) else (3 * n + 4, .B, n + 2)

/-- The law of a whole crossing, with any chain of runs behind the cursor. -/
theorem cross_run {xs : List Nat} (hx : ∀ x ∈ xs, 2 ≤ x) (md : Mode) (m n k : Nat) (T : Tape) (hn : 1 ≤ n)
    (hk : 1 ≤ k) :
    Reach (E (run (m + 1 + (crossing md n).2.2) (Ch xs (ent md n (P k T)))))
      (E (run (m + 1) (Ch xs (P (crossing md n).1 (ent (crossing md n).2.1 k T))))) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  cases md
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨n / 2 - 1, by omega⟩
      rw [show crossing .A (2 * j + 2) = _ from ite_eq_right (by omega)]; dsimp only
      have h1 := r_one hx (m + 2 * j + 3) 1 (run (2 * j + 1) (P (k + 1) T))
      have h2 := walk hx j (m + 3) 3 1 (P (k + 1) T)
      have h3 := end_odd hx m (3 + 6 * j) k T
      rw [show m + 1 + (2 * j + 2 + 2) = m + 2 * j + 3 + 2 by omega,
        show 3 * (2 * j + 2) + 4 = 3 + 6 * j + 7 by omega]
      refine Reach.trans h1 (Reach.trans ?_ h3)
      rw [show m + 2 * j + 3 + 1 = m + 3 + 1 + 2 * j by omega]; exact h2
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
      rw [show crossing .A (2 * j + 1) = _ from ite_eq_left h]; dsimp only
      have h1 := r_one hx (m + 2 * j + 1) 1 (run (2 * j) (P (k + 1) T))
      have h2 := walk hx j (m + 1) 3 0 (P (k + 1) T)
      have h3 := end_even hx m (1 + 6 * j) (k + 1) T
      rw [show m + 1 + (2 * j + 1 + 1) = m + 2 * j + 1 + 2 by omega,
        show 3 * (2 * j + 1) = 1 + 6 * j + 2 by omega]
      refine Reach.trans h1 (Reach.trans ?_ h3)
      rw [show m + 2 * j + 1 + 1 = m + 1 + 1 + 2 * j by omega, show 1 + 6 * j + 2 = 3 + 6 * j by omega]; exact h2
  · have e : ∀ X, P 3 (cons false (app [true, false] X)) = P 4 (cons false X) := fun X => rfl
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
      rw [show crossing .B (2 * j) = _ from ite_eq_right (by omega)]; dsimp only
      have h1 := r_one hx (m + 2 * j + 1) 1 (app [true, false] (run (2 * j) (P (k + 1) T)))
      have h2 := walk hx j (m + 1) 4 0 (P (k + 1) T)
      have h3 := end_even hx m (2 + 6 * j) (k + 1) T
      rw [e] at h1
      rw [show m + 1 + (2 * j + 2) = m + 2 * j + 1 + 2 by omega,
        show 3 * (2 * j) + 4 = 2 + 6 * j + 2 by omega]
      refine Reach.trans h1 (Reach.trans ?_ h3)
      rw [show m + 2 * j + 1 + 1 = m + 1 + 1 + 2 * j by omega, show 2 + 6 * j + 2 = 4 + 6 * j by omega]; exact h2
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
      rw [show crossing .B (2 * j + 1) = _ from ite_eq_left h]; dsimp only
      have h1 := r_one hx (m + 2 * j + 3) 1 (app [true, false] (run (2 * j + 1) (P (k + 1) T)))
      have h2 := walk hx j (m + 3) 4 1 (P (k + 1) T)
      have h3 := end_odd hx m (4 + 6 * j) k T
      rw [e] at h1
      rw [show m + 1 + (2 * j + 1 + 3) = m + 2 * j + 3 + 2 by omega,
        show 3 * (2 * j + 1) + 8 = 4 + 6 * j + 7 by omega]
      refine Reach.trans h1 (Reach.trans ?_ h3)
      rw [show m + 2 * j + 3 + 1 = m + 3 + 1 + 2 * j by omega]; exact h2

theorem two_le_crossing (md : Mode) (n : Nat) (hn : 1 ≤ n) : 2 ≤ (crossing md n).1 := by
  cases md <;> simp only [crossing] <;> split <;> simp only <;> omega

/-- The runs `n, ns` crossed one after the other, up to the entry into the last one: (new runs, mode there, its
length, rounds spent). -/
def trip : Mode → Nat → List Nat → List Nat × Mode × Nat × Nat
  | md, n, [] => ([], md, n, 0)
  | md, n, k :: ks =>
    let c := crossing md n
    let t := trip c.2.1 k ks
    (c.1 :: t.1, t.2.1, t.2.2.1, c.2.2 + t.2.2.2)

/-- A whole trip of the cursor over a list of runs of any length; `T` is whatever follows the last one. -/
theorem cross_list (ns : List Nat) : ∀ (md : Mode) (n m : Nat) (xs : List Nat) (T : Tape), (∀ x ∈ xs, 2 ≤ x) →
    1 ≤ n → (∀ x ∈ ns, 1 ≤ x) →
    Reach (E (run (m + 1 + (trip md n ns).2.2.2) (Ch xs (ent md n (Ch ns T)))))
      (E (run (m + 1) (Ch (xs ++ (trip md n ns).1) (ent (trip md n ns).2.1 (trip md n ns).2.2.1 T)))) := by
  induction ns with
  | nil => intro md n m xs T _ _ _; simpa [trip] using Reach.refl _
  | cons k ks ih =>
    intro md n m xs T hx hn hks
    have hk := hks k (List.mem_cons_self ..)
    have h1 := cross_run hx md (m + (trip (crossing md n).2.1 k ks).2.2.2) n k (Ch ks T) hn hk
    have h2 := ih (crossing md n).2.1 k m (xs ++ [(crossing md n).1]) T (by
      intro x hx'
      rcases List.mem_append.mp hx' with h | h
      · exact hx x h
      · rw [List.mem_singleton.mp h]; exact two_le_crossing md n hn) hk (fun x h => hks x (List.mem_cons_of_mem _ h))
    simp only [trip]
    rw [show m + 1 + ((crossing md n).2.2 + (trip (crossing md n).2.1 k ks).2.2.2) =
      m + (trip (crossing md n).2.1 k ks).2.2.2 + 1 + (crossing md n).2.2 by omega]
    refine Reach.trans h1 ?_
    rw [show m + (trip (crossing md n).2.1 k ks).2.2.2 + 1 = m + 1 + (trip (crossing md n).2.1 k ks).2.2.2 by omega]
    simpa only [Ch, sq_append, sq_cons, sq_nil, List.append_assoc, List.singleton_append] using h2

/-! ## The first run after a birth -/

/-- Double rounds in the first run:  `m "0" 2j+e -> m+4j "0" e`. -/
theorem first_walk (j : Nat) : ∀ (m e : Nat) (X : Tape),
    Reach (E (run m (cons false (run (2 * j + e) X)))) (E (run (m + 4 * j) (cons false (run e X)))) := by
  induction j with
  | zero => intro m e X; simpa using Reach.refl _
  | succ j ih =>
    intro m e X
    have h1 := round_first (turn_zero m (cons true (run (2 * j + e) X)))
    have h2 := round_first (turn_one (1 + (m + 2)) (run (2 * j + e) X))
    rw [run_run] at h1 h2
    rw [show 2 * (j + 1) + e = (2 * j + e) + 2 by omega, show m + 4 * (j + 1) = 1 + (1 + (m + 2)) + 4 * j by omega]
    exact Reach.trans h1 (Reach.trans h2 (ih _ e X))

/-! ## The end of the tape -/

/-- `K` units `| 1` and then blank tape. -/
def ones (K : Nat) : Tape := sq P (List.replicate K 1) blank

/-- The way back over units `| 1` (the head carries a 1 on its left). -/
theorem back_ones (K : Nat) : ∀ (L X V : Tape), cons false X = run 1 V → ∃ n X',
    steps n ⟨cons true (sqr gR (List.replicate K 1) L), cons true X, .A⟩ = some ⟨cons true L, cons true X', .A⟩ ∧
      app [false, false, true, true, false] (cons false X') = sq P (List.replicate (K + 1) 1) V := by
  induction K with
  | zero => intro L X V h; exact ⟨0, X, rfl, by rw [h]; rfl⟩
  | succ K ih =>
    intro L X V h
    have e : sqr gR (List.replicate (K + 1) 1) L = gR 1 (sqr gR (List.replicate K 1) L) := by
      rw [sqr_eq, List.reverse_replicate, List.replicate_succ, sq_cons, sqr_eq, List.reverse_replicate]
    have h1 : steps 7 ⟨cons true (gR 1 (sqr gR (List.replicate K 1) L)), cons true X, .A⟩ =
        some ⟨cons true (sqr gR (List.replicate K 1) L),
          cons true (app [true, false, false, true, true, false] (cons false X)), .A⟩ := rfl
    obtain ⟨n, X', h2, e2⟩ := ih L (app [true, false, false, true, true, false] (cons false X)) (P 1 V) (by rw [h]; rfl)
    refine ⟨_, X', by rw [e]; exact steps_seq Cursor.trans h1 h2, e2.trans ?_⟩
    rw [List.replicate_succ' (n := K + 1), sq_append]; rfl

/-- At the end of the tape the head turns and leaves one more unit `| 1`. -/
theorem turn_end (a K : Nat) : Turn (a + 2) (ones K) (run a (ones (K + 1))) := by
  intro L
  obtain ⟨n1, h1⟩ := pass_list (List.replicate K 1) (run (a + 2) L) blank
  have h2 : ∀ L', steps 3 ⟨L', blank, .A⟩ = some ⟨cons true L', cons true (cons true blank), .A⟩ := by
    intro L'
    have := R2 0 L' blank
    simpa only [rep_zero, cons_false_blank] using this
  obtain ⟨n3, X', h3, e3⟩ := back_ones K (run (a + 2) L) (cons true blank) blank rfl
  obtain ⟨n4, Z, h4, e4⟩ := L2_run a L X'
  refine ⟨_, Z, steps_seq Cursor.trans h1 (steps_seq Cursor.trans (h2 _) (steps_seq Cursor.trans h3 h4)), ?_⟩
  rw [e4, e3]; rfl

/-- Without a cursor: `j` rounds take `j` pairs off the first run and append `j` units `| 1`. -/
theorem end_rounds {xs : List Nat} (hx : ∀ x ∈ xs, 2 ≤ x) (a : Nat) (ha : 2 ≤ a) (j : Nat) : ∀ K,
    Reach (E (run j (Ch xs (P a (ones K))))) (E (Ch xs (P a (ones (K + j))))) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  induction j with
  | zero => intro K; exact Reach.refl _
  | succ j ih =>
    intro K
    have t := turn_end a K
    rw [show K + (j + 1) = K + 1 + j by omega]
    refine Reach.trans ?_ (ih (K + 1))
    cases j with
    | zero => have h := round_last hx t; rw [P_two] at h; exact h
    | succ j => have h := round j hx t; rw [P_two] at h; exact h

end Cursor
