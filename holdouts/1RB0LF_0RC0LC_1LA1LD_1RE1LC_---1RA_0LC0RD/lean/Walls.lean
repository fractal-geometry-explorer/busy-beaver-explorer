import Machine

/-! # The wall model of 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD

Local rules, each proved for every count and every surrounding tape (`L`, `R`).  Written by `py/rules.py` (bbtools.symtm: a trace of a symbolic run, checked by the kernel).

w = 0101111 (left tape words are written nearest first in Lean), c = 0111110.  Right-mover: `L w^k 010111 B> R`; left-mover: `L w^k F> 0 R`.  Walls: s0 01011, s1 01111, s2 0101101, s3 11, s4 01, s5 1111, s6 0101, s7 011111, s8 1, s9 011; s0, s3, s5 transmit the left-mover, the others reflect it. -/

namespace H66058

open TM

/-- The right end: the head bounces and the tape grows by one cell; one converted block is left. -/
theorem right_end (L : Tape) :
    steps (10) ⟨cons true (cons true (cons true (cons false (cons true (cons false (L)))))), blank, .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (blank)))))))), .F⟩ := by
  have hn : 10 = 10 := by omega
  have h0 : steps 10 ⟨cons true (cons true (cons true (cons false (cons true (cons false (L)))))), blank, .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (blank)))))))), .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The left-mover crosses n blocks of w = 0101111, converting them to c = 0111110 (7 steps each). -/
theorem lm_cross (n : Nat) (L R : Tape) :
    steps (7 * n) ⟨rep (n) [true, true, true, true, false, true, false] (L), cons false (R), .F⟩ = some ⟨L, cons false (rep (n) [false, true, true, true, true, true, false] (R)), .F⟩ := by
  have hn : (n) * 7 = 7 * n := by omega
  have c0 : ∀ L R : Tape, steps 7 ⟨app [true, true, true, true, false, true, false] L, app [false] R, .F⟩ = some ⟨L, app [false] (app [false, true, true, true, true, true, false] R), .F⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 7) ⟨rep (n) [true, true, true, true, false, true, false] (L), cons false (R), .F⟩ = some ⟨L, cons false (rep (n) [false, true, true, true, true, true, false] (R)), .F⟩ :=
    cross_l trans c0 (n) (L) (R)
  exact steps_congr trans hn (h0)

/-- The right-mover crosses n converted blocks, turning them back into w (13 steps each). -/
theorem rm_cross (n : Nat) (L R : Tape) :
    steps (13 * n) ⟨cons true (cons true (cons true (cons false (cons true (cons false (L)))))), rep (n) [false, true, true, true, true, true, false] (R), .B⟩ = some ⟨rep (n) [true, true, true, false, true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (L))))))), R, .B⟩ := by
  have hn : (n) * 13 = 13 * n := by omega
  have c0 : ∀ L R : Tape, steps 13 ⟨app [] L, app [false, true, true, true, true, true, false] R, .B⟩ = some ⟨app [] (app [true, true, true, false, true, false, true] L), R, .B⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 13) ⟨cons true (cons true (cons true (cons false (cons true (cons false (L)))))), rep (n) [false, true, true, true, true, true, false] (R), .B⟩ = some ⟨rep (n) [true, true, true, false, true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (L))))))), R, .B⟩ :=
    cross_r trans c0 (n) (cons true (cons true (cons true (cons false (cons true (cons false (L))))))) (R)
  exact steps_congr trans hn (h0)

/-- Wall s0 = 01011 transmits: the left-mover passes it and the run on its left; it is left as 01110. -/
theorem wall_s0 (a : Nat) (L R : Tape) :
    steps (7 * a + 5) ⟨cons true (cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L)))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨L, cons false (rep (a) [false, true, true, true, true, true, false] (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))), .F⟩ := by
  have hn : 5 + ((a) * 7) = 7 * a + 5 := by omega
  have h0 : steps 5 ⟨cons true (cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L)))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨rep (a) [true, true, true, true, false, true, false] (L), cons false (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R))))))))))))), .F⟩ := rfl
  have c1 : ∀ L R : Tape, steps 7 ⟨app [true, true, true, true, false, true, false] L, app [false] R, .F⟩ = some ⟨L, app [false] (app [false, true, true, true, true, true, false] R), .F⟩ := fun _ _ => rfl
  have h1 : steps ((a) * 7) ⟨rep (a) [true, true, true, true, false, true, false] (L), cons false (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R))))))))))))), .F⟩ = some ⟨L, cons false (rep (a) [false, true, true, true, true, true, false] (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))), .F⟩ :=
    cross_l trans c1 (a) (L) (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))
  exact steps_congr trans hn (steps_seq trans h0 (h1))

/-- Wall s1 = 01111 reflects: the head turns and leaves as a right-mover; the wall becomes s2. -/
theorem wall_s1 (a : Nat) (L R : Tape) :
    steps (32) ⟨cons true (cons true (cons true (cons true (cons false (rep (a + 1) [true, true, true, true, false, true, false] (L)))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))))))))))))))))))), R, .B⟩ := by
  have hn : 32 = 32 := by omega
  have h0 : steps 32 ⟨cons true (cons true (cons true (cons true (cons false (rep (a + 1) [true, true, true, true, false, true, false] (L)))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))))))))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Wall s2 = 0101101 reflects: the head turns and leaves as a right-mover; the wall becomes s3. -/
theorem wall_s2 (a : Nat) (L R : Tape) :
    steps (18) ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L)))))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L)))))))))))))))), R, .B⟩ := by
  have hn : 18 = 18 := by omega
  have h0 : steps 18 ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L)))))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L)))))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Wall s3 = 11 transmits: the left-mover passes it and the run on its left; it is left as 011111110. -/
theorem wall_s3 (a : Nat) (L R : Tape) :
    steps (7 * a + 9) ⟨cons true (cons true (rep (a + 1) [true, true, true, true, false, true, false] (L))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨L, cons false (rep (a) [false, true, true, true, true, true, false] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))))))), .F⟩ := by
  have hn : 9 + ((a) * 7) = 7 * a + 9 := by omega
  have h0 : steps 9 ⟨cons true (cons true (rep (a + 1) [true, true, true, true, false, true, false] (L))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨rep (a) [true, true, true, true, false, true, false] (L), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R))))))))))))))))), .F⟩ := rfl
  have c1 : ∀ L R : Tape, steps 7 ⟨app [true, true, true, true, false, true, false] L, app [false] R, .F⟩ = some ⟨L, app [false] (app [false, true, true, true, true, true, false] R), .F⟩ := fun _ _ => rfl
  have h1 : steps ((a) * 7) ⟨rep (a) [true, true, true, true, false, true, false] (L), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R))))))))))))))))), .F⟩ = some ⟨L, cons false (rep (a) [false, true, true, true, true, true, false] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))))))), .F⟩ :=
    cross_l trans c1 (a) (L) (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))))))
  exact steps_congr trans hn (steps_seq trans h0 (h1))

/-- Wall s4 = 01 reflects: the head turns and leaves as a right-mover; the wall becomes s5. -/
theorem wall_s4 (a : Nat) (L R : Tape) :
    steps (18) ⟨cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (rep (a) [true, true, true, true, false, true, false] (L))))))))))), R, .B⟩ := by
  have hn : 18 = 18 := by omega
  have h0 : steps 18 ⟨cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (rep (a) [true, true, true, true, false, true, false] (L))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Wall s5 = 1111 transmits: the left-mover passes it and the run on its left; it is left as 01111111110. -/
theorem wall_s5 (a : Nat) (L R : Tape) :
    steps (7 * a + 11) ⟨cons true (cons true (cons true (cons true (rep (a + 1) [true, true, true, true, false, true, false] (L))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨L, cons false (rep (a) [false, true, true, true, true, true, false] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))))))))), .F⟩ := by
  have hn : 11 + ((a) * 7) = 7 * a + 11 := by omega
  have h0 : steps 11 ⟨cons true (cons true (cons true (cons true (rep (a + 1) [true, true, true, true, false, true, false] (L))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨rep (a) [true, true, true, true, false, true, false] (L), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R))))))))))))))))))), .F⟩ := rfl
  have c1 : ∀ L R : Tape, steps 7 ⟨app [true, true, true, true, false, true, false] L, app [false] R, .F⟩ = some ⟨L, app [false] (app [false, true, true, true, true, true, false] R), .F⟩ := fun _ _ => rfl
  have h1 : steps ((a) * 7) ⟨rep (a) [true, true, true, true, false, true, false] (L), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R))))))))))))))))))), .F⟩ = some ⟨L, cons false (rep (a) [false, true, true, true, true, true, false] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))))))))), .F⟩ :=
    cross_l trans c1 (a) (L) (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))))))))
  exact steps_congr trans hn (steps_seq trans h0 (h1))

/-- Wall s6 = 0101 reflects: the head turns and leaves as a right-mover; the wall becomes s7. -/
theorem wall_s6 (a : Nat) (L R : Tape) :
    steps (18) ⟨cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))))))))))), R, .B⟩ := by
  have hn : 18 = 18 := by omega
  have h0 : steps 18 ⟨cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Wall s7 = 011111 reflects: the head turns and leaves as a right-mover; the wall becomes s8. -/
theorem wall_s7 (a : Nat) (L R : Tape) :
    steps (30) ⟨cons true (cons true (cons true (cons true (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (rep (a) [true, true, true, true, false, true, false] (L))))))))))))))), R, .B⟩ := by
  have hn : 30 = 30 := by omega
  have h0 : steps 30 ⟨cons true (cons true (cons true (cons true (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (rep (a) [true, true, true, true, false, true, false] (L))))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Wall s8 = 1 reflects: the head turns and leaves as a right-mover; the wall becomes s9. -/
theorem wall_s8 (a : Nat) (L R : Tape) :
    steps (30) ⟨cons true (rep (a + 1) [true, true, true, true, false, true, false] (L)), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))))))))))))))), R, .B⟩ := by
  have hn : 30 = 30 := by omega
  have h0 : steps 30 ⟨cons true (rep (a + 1) [true, true, true, true, false, true, false] (L)), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Wall s9 = 011 reflects: the head turns and leaves as a right-mover; the wall becomes s0. -/
theorem wall_s9 (a : Nat) (L R : Tape) :
    steps (26) ⟨cons true (cons true (cons false (rep (a + 1) [true, true, true, true, false, true, false] (L)))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))))))))))))))))), R, .B⟩ := by
  have hn : 26 = 26 := by omega
  have h0 : steps 26 ⟨cons true (cons true (cons false (rep (a + 1) [true, true, true, true, false, true, false] (L)))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep (a) [true, true, true, true, false, true, false] (L))))))))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The right-mover crosses the converted wall 01110 (left by s0); the wall becomes s1. -/
theorem xcross_s0 (L R : Tape) :
    steps (22) ⟨cons true (cons true (cons true (cons false (cons true (cons false (L)))))), cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))))))))))), R, .B⟩ := by
  have hn : 22 = 22 := by omega
  have h0 : steps 22 ⟨cons true (cons true (cons true (cons false (cons true (cons false (L)))))), cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The right-mover crosses the converted wall 011111110 (left by s3); the wall becomes s4. -/
theorem xcross_s3 (L R : Tape) :
    steps (30) ⟨cons true (cons true (cons true (cons false (cons true (cons false (L)))))), cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))))))))))))))), R, .B⟩ := by
  have hn : 30 = 30 := by omega
  have h0 : steps 30 ⟨cons true (cons true (cons true (cons false (cons true (cons false (L)))))), cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The right-mover crosses the converted wall 01111111110 (left by s5); the wall becomes s6. -/
theorem xcross_s5 (L R : Tape) :
    steps (34) ⟨cons true (cons true (cons true (cons false (cons true (cons false (L)))))), cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))))))))))))))))), R, .B⟩ := by
  have hn : 34 = 34 := by omega
  have h0 : steps 34 ⟨cons true (cons true (cons true (cons false (cons true (cons false (L)))))), cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))))))))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))))))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The left end 1101 reflects and becomes 111111. -/
theorem lam_1101 (R : Tape) :
    steps (18) ⟨cons true (cons false (cons true (cons true (blank)))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (blank)))))))))))), R, .B⟩ := by
  have hn : 18 = 18 := by omega
  have h0 : steps 18 ⟨cons true (cons false (cons true (cons true (blank)))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (blank)))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The left end 111101111 reflects and becomes 1101. -/
theorem lam_111101111 (R : Tape) :
    steps (32) ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (blank))))))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (blank))))))))))))))))), R, .B⟩ := by
  have hn : 32 = 32 := by omega
  have h0 : steps 32 ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (blank))))))))), cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (blank))))))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

end H66058

