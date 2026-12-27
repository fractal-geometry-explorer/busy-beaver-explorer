import MainLoop

/-!
# The rounds of a pass, for any tape around them

A *round* runs from one turn at the left end of the a-block to the next (the table "Three kinds of rounds" of the
README).  With `L` any tape left of the block of 1s and `R` any tape right of the b-block:

* `EAT k r Y`  is  `L 1^k B> 0 a^r 0 a b^Y R`,
* `UNW k X Y`  is  `L 1^k C> 1 a^X 0 a b^Y R`   (a = `10`, b = `110`, left tape written in tape order).

Proved here: `eats` (j eat rounds: two words a become one b, one more 1), `close` (r = 2), `convE` and `convO`
(r = 1 with an even and an odd b-block: the b's are converted back into a's in one sweep), `unwinds` (three 1s
become one b per round).  Kernel only.
-/

set_option maxRecDepth 100000

namespace H68492

open TM

def EAT (L R : Tape) (k r Y : Nat) : Cfg St :=
  ⟨rep k [true] L, cons false (rep r [true, false] (cons false (cons true (cons false (rep Y [true, true, false] R))))), .B⟩

def UNW (L R : Tape) (k X Y : Nat) : Cfg St :=
  ⟨rep k [true] L, cons true (rep X [true, false] (cons false (cons true (cons false (rep Y [true, true, false] R))))), .C⟩

theorem eat (Y k r : Nat) (L R : Tape) :
    steps (6 * r + 17) ⟨rep (k) [true] (L), cons false (rep (r + 3) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))), .B⟩ = some ⟨cons true (rep (k) [true] (L)), cons false (cons true (rep (r) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))), .B⟩ := by
  have h0 : steps 3 ⟨rep (k) [true] (L), cons false (rep (r + 3) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))), .B⟩ = some ⟨cons true (cons false (cons true (rep (k) [true] (L)))), rep (r + 2) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 4 ⟨app [true] L, app [true, false] R, .D⟩ = some ⟨app [true] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(cons true (L)), rep n [true, false] R, .D⟩ = some ⟨(cons true (rep n [true, false] L)), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((r + 2) * 4) ⟨cons true (cons false (cons true (rep (k) [true] (L)))), rep (r + 2) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))), .D⟩ = some ⟨cons true (rep (r + 2) [true, false] (cons false (cons true (rep (k) [true] (L))))), cons false (cons true (cons false (rep (Y) [true, true, false] (R)))), .D⟩ :=
    g1 (r + 2) (cons false (cons true (rep (k) [true] (L)))) (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))
  have h2 : steps 5 ⟨cons true (rep (r + 2) [true, false] (cons false (cons true (rep (k) [true] (L))))), cons false (cons true (cons false (rep (Y) [true, true, false] (R)))), .D⟩ = some ⟨rep (r) [true, false] (cons false (cons true (rep (k) [true] (L)))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((r) * 2) ⟨rep (r) [true, false] (cons false (cons true (rep (k) [true] (L)))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .D⟩ = some ⟨cons false (cons true (rep (k) [true] (L))), cons false (rep (r) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .D⟩ :=
    g3 (r) (cons false (cons true (rep (k) [true] (L)))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))
  have h4 : steps 1 ⟨cons false (cons true (rep (k) [true] (L))), cons false (rep (r) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .D⟩ = some ⟨cons true (rep (k) [true] (L)), cons false (cons true (rep (r) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 3 + ((r + 2) * 4 + (5 + ((r) * 2 + (1))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

theorem close (Y k : Nat) (L R : Tape) :
    steps (24) ⟨rep (k + 6) [true] (L), cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .B⟩ = some ⟨rep (k + 2) [true] (L), cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))))), .C⟩ := by
  have h0 : steps 24 ⟨rep (k + 6) [true] (L), cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .B⟩ = some ⟨rep (k + 2) [true] (L), cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))))), .C⟩ := rfl
  exact steps_congr trans (a := 24) (by omega) (h0)

theorem convE (Y k z : Nat) (L R : Tape) :
    steps (20 * Y + 77) ⟨rep (k + 7) [true] (L), cons false (cons true (cons false (cons false (cons true (cons false (rep (Y + 2) [true, true, false, true, true, false] (rep (z + 3) [true, false] (R)))))))), .B⟩ = some ⟨rep (k + 2) [true] (L), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (Y + 1) [false, true, false, true, false, true] (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z + 2) [true, false] (R))))))))))))))))))))), .C⟩ := by
  have h0 : steps 20 ⟨rep (k + 7) [true] (L), cons false (cons true (cons false (cons false (cons true (cons false (rep (Y + 2) [true, true, false, true, true, false] (rep (z + 3) [true, false] (R)))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))))), rep (Y + 2) [true, true, false, true, true, false] (rep (z + 3) [true, false] (R)), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 14 ⟨app [true, true] L, app [true, true, false, true, true, false] R, .B⟩ = some ⟨app [true, true] (app [true, false, true, false, true, false] L), R, .B⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 14) ⟨(cons true (cons true (L))), rep n [true, true, false, true, true, false] R, .B⟩ = some ⟨(cons true (cons true (rep n [true, false, true, false, true, false] L))), R, .B⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((Y + 2) * 14) ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))))), rep (Y + 2) [true, true, false, true, true, false] (rep (z + 3) [true, false] (R)), .B⟩ = some ⟨cons true (cons true (rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))))), rep (z + 3) [true, false] (R), .B⟩ :=
    g1 (Y + 2) (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))) (rep (z + 3) [true, false] (R))
  have h2 : steps 14 ⟨cons true (cons true (rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))))), rep (z + 3) [true, false] (R), .B⟩ = some ⟨rep (Y + 1) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))), cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z + 2) [true, false] (R))))))))))), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 6 ⟨app [true, false, true, false, true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true, false, true, false, true] R), .D⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 6) ⟨rep n [true, false, true, false, true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true, false, true, false, true] R)), .D⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((Y + 1) * 6) ⟨rep (Y + 1) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))), cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z + 2) [true, false] (R))))))))))), .D⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))), cons false (rep (Y + 1) [false, true, false, true, false, true] (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z + 2) [true, false] (R)))))))))))), .D⟩ :=
    g3 (Y + 1) (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))) (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z + 2) [true, false] (R)))))))))))
  have h4 : steps 9 ⟨cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))), cons false (rep (Y + 1) [false, true, false, true, false, true] (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z + 2) [true, false] (R)))))))))))), .D⟩ = some ⟨rep (k + 2) [true] (L), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (Y + 1) [false, true, false, true, false, true] (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z + 2) [true, false] (R))))))))))))))))))))), .C⟩ := rfl
  exact steps_congr trans (a := 20 + ((Y + 2) * 14 + (14 + ((Y + 1) * 6 + (9))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

theorem convO (Y k w z : Nat) (L R : Tape) :
    steps (20 * Y + 6 * z + 101) ⟨rep (k + 7) [true] (L), cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y + 2) [true, true, false, true, true, false] (rep (z + 3) [true, false] (cons false (cons true (cons false (rep (w + 2) [true, true, false] (R))))))))))))))), .B⟩ = some ⟨rep (k + 2) [true] (L), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (Y + 2) [false, true, false, true, false, true] (rep (z + 1) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (w + 2) [true, true, false] (R)))))))))))))))))))))))), .C⟩ := by
  have h0 : steps 29 ⟨rep (k + 7) [true] (L), cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y + 2) [true, true, false, true, true, false] (rep (z + 3) [true, false] (cons false (cons true (cons false (rep (w + 2) [true, true, false] (R))))))))))))))), .B⟩ = some ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))))))), rep (Y + 2) [true, true, false, true, true, false] (rep (z + 3) [true, false] (cons false (cons true (cons false (rep (w + 2) [true, true, false] (R)))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 14 ⟨app [true] L, app [true, true, false, true, true, false] R, .D⟩ = some ⟨app [true] (app [true, false, true, false, true, false] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 14) ⟨(cons true (L)), rep n [true, true, false, true, true, false] R, .D⟩ = some ⟨(cons true (rep n [true, false, true, false, true, false] L)), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((Y + 2) * 14) ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))))))), rep (Y + 2) [true, true, false, true, true, false] (rep (z + 3) [true, false] (cons false (cons true (cons false (rep (w + 2) [true, true, false] (R)))))), .D⟩ = some ⟨cons true (rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))))))))), rep (z + 3) [true, false] (cons false (cons true (cons false (rep (w + 2) [true, true, false] (R))))), .D⟩ :=
    g1 (Y + 2) (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))))))) (rep (z + 3) [true, false] (cons false (cons true (cons false (rep (w + 2) [true, true, false] (R))))))
  have c2 : ∀ L R : Tape, steps 4 ⟨app [true] L, app [true, false] R, .D⟩ = some ⟨app [true] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(cons true (L)), rep n [true, false] R, .D⟩ = some ⟨(cons true (rep n [true, false] L)), R, .D⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((z + 3) * 4) ⟨cons true (rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))))))))), rep (z + 3) [true, false] (cons false (cons true (cons false (rep (w + 2) [true, true, false] (R))))), .D⟩ = some ⟨cons true (rep (z + 3) [true, false] (rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))))))))), cons false (cons true (cons false (rep (w + 2) [true, true, false] (R)))), .D⟩ :=
    g2 (z + 3) (rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))))))))) (cons false (cons true (cons false (rep (w + 2) [true, true, false] (R)))))
  have h3 : steps 5 ⟨cons true (rep (z + 3) [true, false] (rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))))))))), cons false (cons true (cons false (rep (w + 2) [true, true, false] (R)))), .D⟩ = some ⟨rep (z + 1) [true, false] (rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))))))))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (w + 2) [true, true, false] (R))))))))), .D⟩ := rfl
  have c4 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g4 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c4 n
  have h4 : steps ((z + 1) * 2) ⟨rep (z + 1) [true, false] (rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))))))))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (w + 2) [true, true, false] (R))))))))), .D⟩ = some ⟨rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))))))), cons false (rep (z + 1) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (w + 2) [true, true, false] (R)))))))))), .D⟩ :=
    g4 (z + 1) (rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))))))))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (w + 2) [true, true, false] (R)))))))))
  have c5 : ∀ L R : Tape, steps 6 ⟨app [true, false, true, false, true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true, false, true, false, true] R), .D⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 6) ⟨rep n [true, false, true, false, true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true, false, true, false, true] R)), .D⟩ := fun n => cross_l trans c5 n
  have h5 : steps ((Y + 2) * 6) ⟨rep (Y + 2) [true, false, true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))))))), cons false (rep (z + 1) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (w + 2) [true, true, false] (R)))))))))), .D⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))))))), cons false (rep (Y + 2) [false, true, false, true, false, true] (rep (z + 1) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (w + 2) [true, true, false] (R))))))))))), .D⟩ :=
    g5 (Y + 2) (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L)))))))))))) (rep (z + 1) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (w + 2) [true, true, false] (R))))))))))
  have h6 : steps 13 ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (k + 5) [true] (L))))))))))), cons false (rep (Y + 2) [false, true, false, true, false, true] (rep (z + 1) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (w + 2) [true, true, false] (R))))))))))), .D⟩ = some ⟨rep (k + 2) [true] (L), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (Y + 2) [false, true, false, true, false, true] (rep (z + 1) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (w + 2) [true, true, false] (R)))))))))))))))))))))))), .C⟩ := rfl
  exact steps_congr trans (a := 29 + ((Y + 2) * 14 + ((z + 3) * 4 + (5 + ((z + 1) * 2 + ((Y + 2) * 6 + (13))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

theorem unwind1 (X Y k : Nat) (L R : Tape) :
    steps (6 * X + 21) ⟨rep (k + 3) [true] (L), cons true (rep (X + 3) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))), .C⟩ = some ⟨rep (k) [true] (L), cons true (cons true (cons false (cons true (cons false (cons true (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))))))), .C⟩ := by
  have h0 : steps 3 ⟨rep (k + 3) [true] (L), cons true (rep (X + 3) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))), .C⟩ = some ⟨cons true (cons true (cons false (rep (k + 3) [true] (L)))), rep (X + 2) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 4 ⟨app [true] L, app [true, false] R, .D⟩ = some ⟨app [true] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(cons true (L)), rep n [true, false] R, .D⟩ = some ⟨(cons true (rep n [true, false] L)), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((X + 2) * 4) ⟨cons true (cons true (cons false (rep (k + 3) [true] (L)))), rep (X + 2) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))), .D⟩ = some ⟨cons true (rep (X + 2) [true, false] (cons true (cons false (rep (k + 3) [true] (L))))), cons false (cons true (cons false (rep (Y) [true, true, false] (R)))), .D⟩ :=
    g1 (X + 2) (cons true (cons false (rep (k + 3) [true] (L)))) (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))
  have h2 : steps 5 ⟨cons true (rep (X + 2) [true, false] (cons true (cons false (rep (k + 3) [true] (L))))), cons false (cons true (cons false (rep (Y) [true, true, false] (R)))), .D⟩ = some ⟨rep (X) [true, false] (cons true (cons false (rep (k + 3) [true] (L)))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((X) * 2) ⟨rep (X) [true, false] (cons true (cons false (rep (k + 3) [true] (L)))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .D⟩ = some ⟨cons true (cons false (rep (k + 3) [true] (L))), cons false (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .D⟩ :=
    g3 (X) (cons true (cons false (rep (k + 3) [true] (L)))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))
  have h4 : steps 5 ⟨cons true (cons false (rep (k + 3) [true] (L))), cons false (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .D⟩ = some ⟨rep (k) [true] (L), cons true (cons true (cons false (cons true (cons false (cons true (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))))))), .C⟩ := rfl
  exact steps_congr trans (a := 3 + ((X + 2) * 4 + (5 + ((X) * 2 + (5))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- One eat round. -/
theorem eat1 (L R : Tape) (k r Y : Nat) : ∃ t, steps t (EAT L R k (r + 3) Y) = some (EAT L R (k + 1) (r + 1) (Y + 1)) := by
  refine ⟨_, (eat Y k r L R).trans ?_⟩
  unfold EAT
  rw [← rot r, show k + 1 = 1 + k from Nat.add_comm _ _, rep_add 1 k, show Y + 1 = 1 + Y from Nat.add_comm _ _, rep_add 1 Y]
  rfl

/-- **`j` eat rounds.** -/
theorem eats (L R : Tape) (j : Nat) : ∀ (k r Y : Nat), ∃ t,
    steps t (EAT L R k (r + 2 * j + 1) Y) = some (EAT L R (k + j) (r + 1) (Y + j)) := by
  induction j with
  | zero => intro k r Y; exact ⟨0, rfl⟩
  | succ j ih =>
    intro k r Y
    obtain ⟨t1, h1⟩ := eat1 L R k (r + 2 * j) Y
    obtain ⟨t2, h2⟩ := ih (k + 1) r (Y + 1)
    rw [show r + 2 * j + 1 + 2 = r + 2 * (j + 1) + 1 by omega] at h1
    rw [show k + 1 + j = k + (j + 1) by omega, show Y + 1 + j = Y + (j + 1) by omega] at h2
    exact ⟨_, steps_seq trans h1 h2⟩

/-- One unwind round. -/
theorem unw1 (L R : Tape) (k X Y : Nat) : ∃ t, steps t (UNW L R (k + 3) (X + 3) Y) = some (UNW L R k (X + 3) (Y + 1)) := by
  refine ⟨_, (unwind1 X Y k L R).trans ?_⟩
  unfold UNW
  rw [show X + 3 = (X + 2) + 1 from rfl, ← rot (X + 2), show Y + 1 = 1 + Y from Nat.add_comm _ _, rep_add 1 Y]
  rfl

/-- **`i` unwind rounds.** -/
theorem unwinds (L R : Tape) (X : Nat) (i : Nat) : ∀ (k Y : Nat), ∃ t,
    steps t (UNW L R (k + 3 * i) (X + 3) Y) = some (UNW L R k (X + 3) (Y + i)) := by
  induction i with
  | zero => intro k Y; exact ⟨0, rfl⟩
  | succ i ih =>
    intro k Y
    obtain ⟨t1, h1⟩ := unw1 L R (k + 3 * i) X Y
    obtain ⟨t2, h2⟩ := ih k (Y + 1)
    rw [show k + 3 * i + 3 = k + 3 * (i + 1) by omega] at h1
    rw [show Y + 1 + i = Y + (i + 1) by omega] at h2
    exact ⟨_, steps_seq trans h1 h2⟩

/-- **Close** (r = 2): `EAT (k+6) 2 Y` reaches `UNW (k+2) 1 (Y+2)`. -/
theorem close_round (L R : Tape) (k Y : Nat) : ∃ t, steps t (EAT L R (k + 6) 2 Y) = some (UNW L R (k + 2) 1 (Y + 2)) := by
  refine ⟨_, (close Y k L R).trans ?_⟩
  unfold UNW
  rw [show Y + 2 = 2 + Y from Nat.add_comm _ _, rep_add 2 Y]
  rfl

theorem rep_one' (w : List Bool) (s : Tape) : rep 1 w s = app w s := rfl

theorem rep_two : ∀ (n : Nat) (s : Tape), rep n [true, true, false, true, true, false] s = rep (2 * n) [true, true, false] s
  | 0, _ => rfl
  | n + 1, s => by rw [show 2 * (n + 1) = 2 + 2 * n by omega, rep_add 2 (2 * n), ← rep_two n s]; rfl

theorem rep_three : ∀ (n : Nat) (s : Tape), rep n [false, true, false, true, false, true] s = rep (3 * n) [false, true] s
  | 0, _ => rfl
  | n + 1, s => by rw [show 3 * (n + 1) = 3 + 3 * n by omega, rep_add 3 (3 * n), ← rep_three n s]; rfl

/-- **Convert, even b-block** (r = 1): `EAT (k+7) 1 (2Y+4)` in front of `a^(z+3)` reaches `UNW (k+2) (3Y+10) 1`
in front of `a^(z+1)`. -/
theorem convE_round (L R : Tape) (k Y z : Nat) : ∃ t,
    steps t (EAT L (rep (z + 3) [true, false] R) (k + 7) 1 (2 * Y + 4)) =
      some (UNW L (rep (z + 1) [true, false] R) (k + 2) (3 * Y + 10) 1) := by
  refine ⟨20 * Y + 77, ?_⟩
  unfold EAT UNW
  rw [show 2 * Y + 4 = 2 * (Y + 2) by omega, ← rep_two]
  simp only [rep_one', app]
  rw [convE Y k z L R]
  rw [rep_three, rot, show 3 * Y + 10 = 4 + (3 * (Y + 1) + 1 + 2) by omega, rep_add 4, rep_add (3 * (Y + 1) + 1) 2]
  rfl

/-- **Convert, odd b-block** (r = 1): `EAT (k+7) 1 (2Y+5)` in front of `a^(z+3) 0 a b^(w+2)` reaches
`UNW (k+2) (3Y+z+14) (w+3)`. -/
theorem convO_round (L R : Tape) (k Y z w : Nat) : ∃ t,
    steps t (EAT L (rep (z + 3) [true, false] (cons false (cons true (cons false (rep (w + 2) [true, true, false] R))))) (k + 7) 1 (2 * Y + 5)) =
      some (UNW L R (k + 2) (3 * Y + z + 14) (w + 3)) := by
  refine ⟨20 * Y + 6 * z + 101, ?_⟩
  unfold EAT UNW
  rw [show 2 * Y + 5 = 1 + 2 * (Y + 2) by omega, rep_add 1, ← rep_two]
  simp only [rep_one', app]
  rw [convO Y k w z L R]
  rw [rep_three, ← rep_add, show 3 * Y + z + 14 = 6 + (3 * (Y + 2) + (z + 1) + 1) by omega, rep_add 6, rot,
    show w + 3 = 1 + (w + 2) by omega, rep_add 1 (w + 2)]
  rfl

end H68492
