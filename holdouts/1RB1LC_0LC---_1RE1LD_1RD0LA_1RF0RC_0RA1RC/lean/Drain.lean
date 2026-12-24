import Machine

/-! # 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC: the drain step of the list of counters

The local sweep lemmas below are proved by symbolic runs (`tools/py/bbtools/symtm.py`); the induction over the list follows them.  Written by the folder's `py/drain.py`; do not edit by hand. -/

namespace H103901

open TM

/-- Left end: the head rebuilds the first two cells and runs right over the wall `(10)^(a+2)`. -/
theorem p0 (a : Nat) (X : Tape) :
    steps (2 * a + 10) ⟨blank, cons true (rep (a + 2) [true, false] (X)), .C⟩ = some ⟨rep (a + 2) [false, true] (cons false (cons true (blank))), cons false (X), .C⟩ := by
  have hn : 6 + (0 + ((a + 2) * 2)) = 2 * a + 10 := by omega
  have h0 : steps 6 ⟨blank, cons true (rep (a + 2) [true, false] (X)), .C⟩ = some ⟨cons false (cons true (blank)), cons false (rep (a + 2) [true, false] (X)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (blank)), cons false (rep (a + 2) [true, false] (X)), .C⟩ = some ⟨cons false (cons true (blank)), rep (a + 2) [false, true] (cons false (X)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a + 2) [true, false] (X)) = rep (a + 2) [false, true] (cons false (X)) from
      rep_rotate (a + 2) [false] [true, false] [false, true] rfl (X)]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .C⟩ = some ⟨app [] (app [false, true] L), R, .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .C⟩ = some ⟨(rep n [false, true] L), R, .C⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((a + 2) * 2) ⟨cons false (cons true (blank)), rep (a + 2) [false, true] (cons false (X)), .C⟩ = some ⟨rep (a + 2) [false, true] (cons false (cons true (blank))), cons false (X), .C⟩ :=
    g2 (a + 2) (cons false (cons true (blank))) (cons false (X))
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- Going right past a separator 0 with a counter behind it: the separator and the counter's first `10` become `111`. -/
theorem rs (L Y : Tape) :
    steps (3) ⟨L, cons false (cons false (cons true (cons false (Y)))), .C⟩ = some ⟨cons true (cons true (cons true (L))), cons false (Y), .C⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨L, cons false (cons false (cons true (cons false (Y)))), .C⟩ = some ⟨cons true (cons true (cons true (L))), cons false (Y), .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going right, C crosses `(01)^b`. -/
theorem rx (b : Nat) (L Y : Tape) :
    steps (2 * b) ⟨L, rep (b) [false, true] (Y), .C⟩ = some ⟨rep (b) [false, true] (L), Y, .C⟩ := by
  have hn : (b) * 2 = 2 * b := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .C⟩ = some ⟨app [] (app [false, true] L), R, .C⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .C⟩ = some ⟨(rep n [false, true] L), R, .C⟩ := fun n => cross_r trans c0 n
  have h0 : steps ((b) * 2) ⟨L, rep (b) [false, true] (Y), .C⟩ = some ⟨rep (b) [false, true] (L), Y, .C⟩ :=
    g0 (b) (L) (Y)
  exact steps_congr trans hn (h0)

/-- The turn: at a separator 1 with a counter behind it, the head takes one `10` from that counter and turns back. -/
theorem tn (L Y : Tape) :
    steps (3) ⟨L, cons false (cons true (cons true (cons false (Y)))), .C⟩ = some ⟨cons true (L), cons false (cons true (cons false (Y))), .D⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨L, cons false (cons true (cons true (cons false (Y)))), .C⟩ = some ⟨cons true (L), cons false (cons true (cons false (Y))), .D⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going left after the turn, D crosses `(01)^d`. -/
theorem dx (d : Nat) (L Y : Tape) :
    steps (4 * d) ⟨rep (d) [true, false] (L), cons false (cons true (Y)), .D⟩ = some ⟨L, cons false (cons true (rep (d) [true, false] (Y))), .D⟩ := by
  have hn : (d) * 4 = 4 * d := by omega
  have c0 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [false, true] R, .D⟩ = some ⟨L, app [false, true] (app [true, false] R), .D⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false] L, (cons false (cons true (R))), .D⟩ = some ⟨L, (cons false (cons true (rep n [true, false] R))), .D⟩ := fun n => cross_l trans c0 n
  have h0 : steps ((d) * 4) ⟨rep (d) [true, false] (L), cons false (cons true (Y)), .D⟩ = some ⟨L, cons false (cons true (rep (d) [true, false] (Y))), .D⟩ :=
    g0 (d) (L) (Y)
  exact steps_congr trans hn (h0)

/-- Going left, D meets the `111` left by the way out and hands over to A. -/
theorem da (L Y : Tape) :
    steps (5) ⟨cons true (cons true (cons true (cons true (L)))), cons false (cons true (Y)), .D⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons true (cons false (Y))))), .A⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons true (cons true (cons true (cons true (L)))), cons false (cons true (Y)), .D⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons true (cons false (Y))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going left, A crosses `(01)^b`. -/
theorem ax (b : Nat) (L Y : Tape) :
    steps (4 * b) ⟨rep (b) [true, false] (L), cons true (Y), .A⟩ = some ⟨L, cons true (rep (b) [false, true] (Y)), .A⟩ := by
  have hn : (b) * 4 = 4 * b := by omega
  have c0 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [false, true] R), .A⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false] L, (cons true (R)), .A⟩ = some ⟨L, (cons true (rep n [false, true] R)), .A⟩ := fun n => cross_l trans c0 n
  have h0 : steps ((b) * 4) ⟨rep (b) [true, false] (L), cons true (Y), .A⟩ = some ⟨L, cons true (rep (b) [false, true] (Y)), .A⟩ :=
    g0 (b) (L) (Y)
  exact steps_congr trans hn (h0)

/-- Going left, A turns a `111` back into a separator 1. -/
theorem la (L Y : Tape) :
    steps (3) ⟨cons true (cons true (cons true (cons true (L)))), cons true (Y), .A⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons true (Y)))), .A⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨cons true (cons true (cons true (cons true (L)))), cons true (Y), .A⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons true (Y)))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Back at the left end: the wall has two more copies of `10`. -/
theorem pf (a : Nat) (Y : Tape) :
    steps (4 * a + 13) ⟨rep (a + 2) [true, false] (cons true (cons false (cons true (blank)))), cons true (cons false (Y)), .A⟩ = some ⟨blank, cons true (cons true (cons false (cons true (rep (a + 2) [false, true] (cons false (Y)))))), .C⟩ := by
  have hn : (a + 2) * 4 + (5) = 4 * a + 13 := by omega
  have c0 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [false, true] R), .A⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false] L, (cons true (R)), .A⟩ = some ⟨L, (cons true (rep n [false, true] R)), .A⟩ := fun n => cross_l trans c0 n
  have h0 : steps ((a + 2) * 4) ⟨rep (a + 2) [true, false] (cons true (cons false (cons true (blank)))), cons true (cons false (Y)), .A⟩ = some ⟨cons true (cons false (cons true (blank))), cons true (rep (a + 2) [false, true] (cons false (Y))), .A⟩ :=
    g0 (a + 2) (cons true (cons false (cons true (blank)))) (cons false (Y))
  have h1 : steps 5 ⟨cons true (cons false (cons true (blank))), cons true (rep (a + 2) [false, true] (cons false (Y))), .A⟩ = some ⟨blank, cons true (cons true (cons false (cons true (rep (a + 2) [false, true] (cons false (Y)))))), .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (h1))

/-- The drain step when the first separator is already 1. -/
theorem b0 (a : Nat) (Y : Tape) :
    steps (6 * a + 28) ⟨blank, cons true (rep (a + 2) [true, false] (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨blank, cons true (cons true (cons false (cons true (cons false (rep (a + 2) [true, false] (cons false (Y))))))), .C⟩ := by
  have hn : 6 + (0 + ((a + 2) * 2 + (3 + (0 + ((a + 2) * 4 + (7)))))) = 6 * a + 28 := by omega
  have h0 : steps 6 ⟨blank, cons true (rep (a + 2) [true, false] (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨cons false (cons true (blank)), cons false (rep (a + 2) [true, false] (cons true (cons true (cons false (Y))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (blank)), cons false (rep (a + 2) [true, false] (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨cons false (cons true (blank)), rep (a + 2) [false, true] (cons false (cons true (cons true (cons false (Y))))), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a + 2) [true, false] (cons true (cons true (cons false (Y))))) = rep (a + 2) [false, true] (cons false (cons true (cons true (cons false (Y))))) from
      rep_rotate (a + 2) [false] [true, false] [false, true] rfl (cons true (cons true (cons false (Y))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .C⟩ = some ⟨app [] (app [false, true] L), R, .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .C⟩ = some ⟨(rep n [false, true] L), R, .C⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((a + 2) * 2) ⟨cons false (cons true (blank)), rep (a + 2) [false, true] (cons false (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨rep (a + 2) [false, true] (cons false (cons true (blank))), cons false (cons true (cons true (cons false (Y)))), .C⟩ :=
    g2 (a + 2) (cons false (cons true (blank))) (cons false (cons true (cons true (cons false (Y)))))
  have h3 : steps 3 ⟨rep (a + 2) [false, true] (cons false (cons true (blank))), cons false (cons true (cons true (cons false (Y)))), .C⟩ = some ⟨cons true (rep (a + 2) [false, true] (cons false (cons true (blank)))), cons false (cons true (cons false (Y))), .D⟩ := rfl
  have h4 : steps 0 ⟨cons true (rep (a + 2) [false, true] (cons false (cons true (blank)))), cons false (cons true (cons false (Y))), .D⟩ = some ⟨rep (a + 2) [true, false] (cons true (cons false (cons true (blank)))), cons false (cons true (cons false (Y))), .D⟩ := by
    simp only [steps_zero, show cons true (rep (a + 2) [false, true] (cons false (cons true (blank)))) = rep (a + 2) [true, false] (cons true (cons false (cons true (blank)))) from
      rep_rotate (a + 2) [true] [false, true] [true, false] rfl (cons false (cons true (blank)))]
  have c5 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [false, true] R, .D⟩ = some ⟨L, app [false, true] (app [true, false] R), .D⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false] L, (cons false (cons true (R))), .D⟩ = some ⟨L, (cons false (cons true (rep n [true, false] R))), .D⟩ := fun n => cross_l trans c5 n
  have h5 : steps ((a + 2) * 4) ⟨rep (a + 2) [true, false] (cons true (cons false (cons true (blank)))), cons false (cons true (cons false (Y))), .D⟩ = some ⟨cons true (cons false (cons true (blank))), cons false (cons true (rep (a + 2) [true, false] (cons false (Y)))), .D⟩ :=
    g5 (a + 2) (cons true (cons false (cons true (blank)))) (cons false (Y))
  have h6 : steps 7 ⟨cons true (cons false (cons true (blank))), cons false (cons true (rep (a + 2) [true, false] (cons false (Y)))), .D⟩ = some ⟨blank, cons true (cons true (cons false (cons true (cons false (rep (a + 2) [true, false] (cons false (Y))))))), .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Four 0s and a 1 in front of C going right: B reads a 1 four steps later. -/
theorem halt5 (L Y : Tape) :
    steps (4) ⟨L, cons false (cons false (cons false (cons false (cons true (Y))))), .C⟩ = some ⟨cons true (cons false (cons true (cons true (L)))), cons true (Y), .B⟩ := by
  have hn : 4 = 4 := by omega
  have h0 : steps 4 ⟨L, cons false (cons false (cons false (cons false (cons true (Y))))), .C⟩ = some ⟨cons true (cons false (cons true (cons true (L)))), cons true (Y), .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-! ## The list of counters

At a visit of the head to the left end the tape is `C> 1 (10)^a s₁ (10)^b₁ s₂ (10)^b₂ ...`: a wall `(10)^a` and a
list of counters `(10)^bᵢ`, each behind a separator `sᵢ` that is one cell, 0 or 1.  The separators are the digits of
a binary counter, lowest digit first.  One trip of the head subtracts one from it: the leading separators 0 become
1, the first separator 1 becomes 0 and its counter loses one copy of `10` (the drain), and the wall gains two.
`drain` proves this for any number of leading separators 0. -/

/-- `c` reaches `c'` in some number of steps. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.of_steps {n : Nat} {c c' : Config} (h : steps n c = some c') : Reach c c' := ⟨n, h⟩

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem Reach.trans {c₁ c₂ c₃ : Config} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) : Reach c₁ c₃ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨a + b, TM.steps_seq H103901.trans ha hb⟩

/-- Counters behind separators 0: `0 (10)^(b+1)` for each `b` of the list, then `S`. -/
def Z : List Nat → Tape → Tape
  | [], S => S
  | b :: bs, S => cons false (rep (b + 1) [true, false] (Z bs S))

/-- Counters behind separators 1: `1 (10)^(b+1)` for each `b` of the list, then `S`. -/
def O : List Nat → Tape → Tape
  | [], S => S
  | b :: bs, S => cons true (rep (b + 1) [true, false] (O bs S))

/-- The left side of the head on the way out, after it has crossed the listed counters (nearest cell first):
each crossed counter is `111 (10)^b`. -/
def Lz : List Nat → Tape → Tape
  | [], L => L
  | b :: bs, L => Lz bs (rep b [false, true] (cons true (cons true (cons true L))))

/-- The right side of the head on the way back, after it has crossed the listed counters: each is `011 (01)^b`. -/
def Wz : List Nat → Tape → Tape
  | [], Y => Y
  | b :: bs, Y => cons false (cons true (cons true (rep b [false, true] (Wz bs Y))))

theorem Z_append (bs : List Nat) (d : Nat) (S : Tape) :
    Z (bs ++ [d]) S = Z bs (cons false (rep (d + 1) [true, false] S)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, Z, ih]

theorem O_append (bs : List Nat) (d : Nat) (S : Tape) :
    O (bs ++ [d]) S = O bs (cons true (rep (d + 1) [true, false] S)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, O, ih]

theorem rot_ft (n : Nat) (T : Tape) : cons false (rep n [true, false] T) = rep n [false, true] (cons false T) :=
  rep_rotate n [false] [true, false] [false, true] rfl T

theorem rot_tf (n : Nat) (T : Tape) : cons true (rep n [false, true] T) = rep n [true, false] (cons true T) :=
  rep_rotate n [true] [false, true] [true, false] rfl T

/-- The way back writes the counters behind separators 1. -/
theorem Wz_zero (bs : List Nat) (X : Tape) : Wz bs (cons false X) = cons false (O bs X) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [Wz, O, ih, ← rot_ft]
    rfl

/-- The way out: the head crosses every counter behind a separator 0. -/
theorem rpass (bs : List Nat) : ∀ (L S : Tape),
    Reach ⟨L, cons false (Z bs S), .C⟩ ⟨Lz bs L, cons false S, .C⟩ := by
  induction bs with
  | nil => intro L S; exact Reach.refl _
  | cons b bs ih =>
    intro L S
    have h1 := rs L (rep b [true, false] (Z bs S))
    have h2 := rx b (cons true (cons true (cons true L))) (cons false (Z bs S))
    rw [← rot_ft] at h2
    exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans (ih _ S))

/-- The way back: the head crosses every counter, leaving it behind a separator 1. -/
theorem lpass (bs : List Nat) : ∀ (L Y : Tape),
    Reach ⟨cons true (Lz bs L), cons true Y, .A⟩ ⟨cons true L, cons true (Wz bs Y), .A⟩ := by
  induction bs with
  | nil => intro L Y; exact Reach.refl _
  | cons b bs ih =>
    intro L Y
    have h0 := ih (rep b [false, true] (cons true (cons true (cons true L)))) Y
    have h1 := ax b (cons true (cons true (cons true (cons true L)))) (Wz bs Y)
    rw [← rot_tf] at h1
    have h2 := la L (rep b [false, true] (Wz bs Y))
    exact h0.trans ((Reach.of_steps h1).trans (Reach.of_steps h2))

theorem Lz_append (bs : List Nat) (d : Nat) : ∀ L : Tape,
    Lz (bs ++ [d]) L = rep d [false, true] (cons true (cons true (cons true (Lz bs L)))) := by
  induction bs with
  | nil => intro L; rfl
  | cons b bs ih => intro L; simp only [List.cons_append, Lz, ih]

/-- The turn at the first separator 1, and the way back across the counter in front of it. -/
theorem turn (d : Nat) (L Y : Tape) :
    Reach ⟨rep d [false, true] (cons true (cons true (cons true L))), cons false (cons true (cons true (cons false Y))), .C⟩
      ⟨cons true L, cons true (Wz [d] (cons false (cons false Y))), .A⟩ := by
  have h1 := tn (rep d [false, true] (cons true (cons true (cons true L)))) Y
  rw [rot_tf] at h1
  have h2 := dx d (cons true (cons true (cons true (cons true L)))) (cons false Y)
  have h3 := da L (rep d [true, false] (cons false Y))
  have e : cons false (rep d [true, false] (cons false Y)) = rep d [false, true] (cons false (cons false Y)) := rot_ft d _
  rw [e] at h3
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans (Reach.of_steps h3))

/-- **The drain step, at least one separator 0 in front.**  From `C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1)
1 (10)^(c+1) R` at the left end the head comes back to the left end with
`C> 1 (10)^(a+4) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 0 (10)^c R`. -/
theorem drain_cons (a c : Nat) (bs : List Nat) (d : Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d]) (cons true (rep (c + 1) [true, false] R)))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O (bs ++ [d]) (cons false (rep c [true, false] R)))), .C⟩ := by
  have h0 := p0 a (Z (bs ++ [d]) (cons true (rep (c + 1) [true, false] R)))
  have h1 := rpass (bs ++ [d]) (rep (a + 2) [false, true] (cons false (cons true blank)))
    (cons true (rep (c + 1) [true, false] R))
  rw [Lz_append] at h1
  have h2 := turn d (Lz bs (rep (a + 2) [false, true] (cons false (cons true blank)))) (rep c [true, false] R)
  have h3 := lpass bs (rep (a + 2) [false, true] (cons false (cons true blank)))
    (Wz [d] (cons false (cons false (rep c [true, false] R))))
  rw [Wz_zero [d]] at h2
  rw [Wz_zero [d], Wz_zero bs, rot_tf] at h3
  have h4 := pf a (O bs (O [d] (cons false (rep c [true, false] R))))
  have e1 : O bs (O [d] (cons false (rep c [true, false] R))) = O (bs ++ [d]) (cons false (rep c [true, false] R)) := by
    rw [O_append]; rfl
  have e2 : ∀ V : Tape, cons true (cons true (cons false (cons true (rep (a + 2) [false, true] (cons false V)))))
      = cons true (rep (a + 4) [true, false] V) := by
    intro V
    have h := rep_app_comm (a + 2) [true, false] V
    simp only [app_cons, app_nil] at h
    rw [rot_tf, h]
    rfl
  rw [e1, e2] at h4
  rw [e1] at h3
  exact (Reach.of_steps h0).trans (h1.trans (h2.trans (h3.trans (Reach.of_steps h4))))

/-- **The drain step for any list.**  `bs` are the counters behind the leading separators 0 (possibly none). -/
theorem drain (a c : Nat) (bs : List Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z bs (cons true (rep (c + 1) [true, false] R)))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O bs (cons false (rep c [true, false] R)))), .C⟩ := by
  rcases List.eq_nil_or_concat bs with h | ⟨bs', d, h⟩
  · subst h
    exact Reach.of_steps (b0 a (rep c [true, false] R))
  · subst h
    rw [List.concat_eq_append]
    exact drain_cons a c bs' d R

/-! ## Where the list can halt

The drain step needs every counter it crosses, and the one it takes from, to be non-empty.  Two empty counters in a
row behind separators 0, followed by a third separator 0 with a non-empty counter, stop the machine: on the way
out C stands on `0 0 0 0 1`.  So whether the list halts depends on the sizes of the counters, not on its shape. -/

/-- C going right onto `0 0 0 0 1` halts. -/
theorem halts_two_empty (L Y : Tape) :
    TM.Halts trans ⟨L, cons false (cons false (cons false (cons false (cons true Y)))), .C⟩ :=
  ⟨4, _, halt5 L Y, rfl⟩

/-- A run on lists that stops is a halting run. -/
theorem halts_of_fsteps {n : Nat} {c c' : TM.FCfg St} (h : TM.fsteps trans n c = some c')
    (hc : TM.fstep trans c' = none) :
    TM.Halts trans c.toCfg :=
  ⟨n, c'.toCfg, by rw [TM.FCfg.steps_eq, h]; rfl, by rw [TM.FCfg.step_eq, hc]; rfl⟩

/-- A list of the shape the run produces that halts: `C> 1 (10)^3 0 (10)^3 1 (10)^2 1 (10)^2` on blank tape, after
six drain steps (466 machine steps).  The two counters of size 2 run out together. -/
theorem small_list_halts :
    TM.Halts trans (TM.FCfg.toCfg ⟨[], [true, true, false, true, false, true, false, false, true, false, true, false,
      true, false, true, true, false, true, false, true, true, false, true, false], .C⟩) := by
  have h : ∃ c', TM.fsteps trans 466 (⟨[], [true, true, false, true, false, true, false, false, true, false, true, false,
      true, false, true, true, false, true, false, true, true, false, true, false], .C⟩ : TM.FCfg St) = some c'
      ∧ TM.fstep trans c' = none := by decide +kernel
  obtain ⟨c', h1, h2⟩ := h
  exact halts_of_fsteps h1 h2

end H103901
