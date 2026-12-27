import Rounds

/-!
# The closed form of one pass

A *left-end tape* is `0^inf B> 0 a^x 0 a b^y R` (`EAT blank R 0 x y` of `Rounds.lean`), or the same with one more 0
in front of `a^x` (`LE0 R x y`).  One pass takes it to the next left-end tape (README, "The pass, decoded"):

* `pass_even`: x = 2n+2 even (n >= 6): eat rounds, close, unwind rounds; with k = n-4 = 3q+r the b-block becomes
  y+n+q+3 and the new head is `a^0`, `a^1` or `0 a^1` for r = 0, 1, 2;
* `pass_oddE`: x = 2n+1 odd (n >= 7) and Y = y+n even: the block of b's is converted, X = 3Y/2+4, the segment
  `a^z` keeps z-2 a's behind a new block of q+2 b's;
* `pass_oddO`: x odd and Y odd: the segment is absorbed, X = (3Y+7)/2+z, the next block gets q+2 more b's.

The new head is `a^(X-1)`, `a^X` or `0 a^X` for r = 0, 1, 2 (`LEA`, `LEB`).  These are the formulas of
`c/pass/pass_model.py`, in the kernel, for any tape `R` beyond the first block.  Kernel only.
-/

set_option maxRecDepth 100000

namespace H68492

open TM

/-- `0^inf B> 0 0 a^x 0 a b^y R`: a left-end tape with a 0 in front of the head. -/
def LE0 (R : Tape) (x y : Nat) : Cfg St :=
  ⟨blank, cons false (cons false (rep x [true, false] (cons false (cons true (cons false (rep y [true, true, false] R)))))), .B⟩

/-- The tape after a pass that ends with `a^1` before unwinding (after a close), by the number r of 1s left over. -/
def LEA (R : Tape) : Nat → Nat → Cfg St
  | 0, y => EAT blank R 0 0 y
  | 1, y => EAT blank R 0 1 y
  | _, y => LE0 R 1 y

/-- The same after a conversion that left `a^(X+3)`. -/
def LEB (R : Tape) (X : Nat) : Nat → Nat → Cfg St
  | 0, y => EAT blank R 0 (X + 2) y
  | 1, y => EAT blank R 0 (X + 3) y
  | _, y => LE0 R (X + 3) y

theorem unwX1 (Y k : Nat) (L R : Tape) :
    steps (9) ⟨rep (k + 3) [true] (L), cons true (cons true (cons false (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))))), .C⟩ = some ⟨rep (k) [true] (L), cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .C⟩ := by
  have h0 : steps 9 ⟨rep (k + 3) [true] (L), cons true (cons true (cons false (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))))), .C⟩ = some ⟨rep (k) [true] (L), cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .C⟩ := rfl
  exact steps_congr trans (a := 9) (by omega) (h0)


theorem endA0 (Y : Nat) (R : Tape) :
    steps (7) ⟨blank, cons true (cons true (cons false (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))))), .C⟩ = some ⟨blank, cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))), .B⟩ := by
  have h0 : steps 7 ⟨blank, cons true (cons true (cons false (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))))), .C⟩ = some ⟨blank, cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))), .B⟩ := rfl
  exact steps_congr trans (a := 7) (by omega) (h0)


theorem endB0 (X Y : Nat) (R : Tape) :
    steps (6 * X + 19) ⟨blank, cons true (rep (X + 3) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))))), .B⟩ := by
  have h0 : steps 3 ⟨blank, cons true (rep (X + 3) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))), .C⟩ = some ⟨cons true (cons true (cons false (blank))), rep (X + 2) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 4 ⟨app [true] L, app [true, false] R, .D⟩ = some ⟨app [true] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(cons true (L)), rep n [true, false] R, .D⟩ = some ⟨(cons true (rep n [true, false] L)), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((X + 2) * 4) ⟨cons true (cons true (cons false (blank))), rep (X + 2) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))), .D⟩ = some ⟨cons true (rep (X + 2) [true, false] (cons true (cons false (blank)))), cons false (cons true (cons false (rep (Y) [true, true, false] (R)))), .D⟩ :=
    g1 (X + 2) (cons true (cons false (blank))) (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))
  have h2 : steps 5 ⟨cons true (rep (X + 2) [true, false] (cons true (cons false (blank)))), cons false (cons true (cons false (rep (Y) [true, true, false] (R)))), .D⟩ = some ⟨rep (X) [true, false] (cons true (cons false (blank))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((X) * 2) ⟨rep (X) [true, false] (cons true (cons false (blank))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .D⟩ = some ⟨cons true (cons false (blank)), cons false (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .D⟩ :=
    g3 (X) (cons true (cons false (blank))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))
  have h4 : steps 3 ⟨cons true (cons false (blank)), cons false (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .D⟩ = some ⟨blank, cons false (cons true (cons false (cons true (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 3 + ((X + 2) * 4 + (5 + ((X) * 2 + (3))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))


theorem endA1 (Y : Nat) (R : Tape) :
    steps (9) ⟨cons true (blank), cons true (cons true (cons false (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))))), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .B⟩ := by
  have h0 : steps 9 ⟨cons true (blank), cons true (cons true (cons false (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))))), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 9) (by omega) (h0)


theorem endB1 (X Y : Nat) (R : Tape) :
    steps (6 * X + 21) ⟨cons true (blank), cons true (rep (X + 3) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))))))), .B⟩ := by
  have h0 : steps 3 ⟨cons true (blank), cons true (rep (X + 3) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))), .C⟩ = some ⟨cons true (cons true (cons false (cons true (blank)))), rep (X + 2) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 4 ⟨app [true] L, app [true, false] R, .D⟩ = some ⟨app [true] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(cons true (L)), rep n [true, false] R, .D⟩ = some ⟨(cons true (rep n [true, false] L)), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((X + 2) * 4) ⟨cons true (cons true (cons false (cons true (blank)))), rep (X + 2) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))), .D⟩ = some ⟨cons true (rep (X + 2) [true, false] (cons true (cons false (cons true (blank))))), cons false (cons true (cons false (rep (Y) [true, true, false] (R)))), .D⟩ :=
    g1 (X + 2) (cons true (cons false (cons true (blank)))) (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))
  have h2 : steps 5 ⟨cons true (rep (X + 2) [true, false] (cons true (cons false (cons true (blank))))), cons false (cons true (cons false (rep (Y) [true, true, false] (R)))), .D⟩ = some ⟨rep (X) [true, false] (cons true (cons false (cons true (blank)))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((X) * 2) ⟨rep (X) [true, false] (cons true (cons false (cons true (blank)))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .D⟩ = some ⟨cons true (cons false (cons true (blank))), cons false (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .D⟩ :=
    g3 (X) (cons true (cons false (cons true (blank)))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))
  have h4 : steps 5 ⟨cons true (cons false (cons true (blank))), cons false (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .D⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 3 + ((X + 2) * 4 + (5 + ((X) * 2 + (5))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))


theorem endA2 (Y : Nat) (R : Tape) :
    steps (10) ⟨cons true (cons true (blank)), cons true (cons true (cons false (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))))), .C⟩ = some ⟨blank, cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))), .B⟩ := by
  have h0 : steps 10 ⟨cons true (cons true (blank)), cons true (cons true (cons false (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))))), .C⟩ = some ⟨blank, cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 10) (by omega) (h0)


theorem endB2 (X Y : Nat) (R : Tape) :
    steps (6 * X + 22) ⟨cons true (cons true (blank)), cons true (rep (X + 3) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))), .C⟩ = some ⟨blank, cons false (cons false (cons true (cons false (cons true (cons false (cons true (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))))))))), .B⟩ := by
  have h0 : steps 3 ⟨cons true (cons true (blank)), cons true (rep (X + 3) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))), .C⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (blank))))), rep (X + 2) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 4 ⟨app [true] L, app [true, false] R, .D⟩ = some ⟨app [true] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(cons true (L)), rep n [true, false] R, .D⟩ = some ⟨(cons true (rep n [true, false] L)), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((X + 2) * 4) ⟨cons true (cons true (cons false (cons true (cons true (blank))))), rep (X + 2) [true, false] (cons false (cons true (cons false (rep (Y) [true, true, false] (R))))), .D⟩ = some ⟨cons true (rep (X + 2) [true, false] (cons true (cons false (cons true (cons true (blank)))))), cons false (cons true (cons false (rep (Y) [true, true, false] (R)))), .D⟩ :=
    g1 (X + 2) (cons true (cons false (cons true (cons true (blank))))) (cons false (cons true (cons false (rep (Y) [true, true, false] (R)))))
  have h2 : steps 5 ⟨cons true (rep (X + 2) [true, false] (cons true (cons false (cons true (cons true (blank)))))), cons false (cons true (cons false (rep (Y) [true, true, false] (R)))), .D⟩ = some ⟨rep (X) [true, false] (cons true (cons false (cons true (cons true (blank))))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((X) * 2) ⟨rep (X) [true, false] (cons true (cons false (cons true (cons true (blank))))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R))))))))), .D⟩ = some ⟨cons true (cons false (cons true (cons true (blank)))), cons false (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .D⟩ :=
    g3 (X) (cons true (cons false (cons true (cons true (blank))))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))
  have h4 : steps 6 ⟨cons true (cons false (cons true (cons true (blank)))), cons false (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))), .D⟩ = some ⟨blank, cons false (cons false (cons true (cons false (cons true (cons false (cons true (rep (X) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (rep (Y) [true, true, false] (R)))))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 3 + ((X + 2) * 4 + (5 + ((X) * 2 + (6))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Unwind rounds with a single word a in front. -/
theorem unwsX1 (L R : Tape) (i : Nat) : ∀ (k Y : Nat), ∃ t,
    steps t (UNW L R (k + 3 * i) 1 Y) = some (UNW L R k 1 (Y + i)) := by
  induction i with
  | zero => intro k Y; exact ⟨0, rfl⟩
  | succ i ih =>
    intro k Y
    have h1 : steps 9 (UNW L R (k + 3 * (i + 1)) 1 Y) = some (UNW L R (k + 3 * i) 1 (Y + 1)) := by
      unfold UNW
      rw [show k + 3 * (i + 1) = (k + 3 * i) + 3 by omega, show Y + 1 = 1 + Y from Nat.add_comm _ _, rep_add 1 Y]
      exact unwX1 Y (k + 3 * i) L R
    obtain ⟨t2, h2⟩ := ih k (Y + 1)
    rw [show Y + 1 + i = Y + (i + 1) by omega] at h2
    exact ⟨_, steps_seq trans h1 h2⟩

theorem endA (R : Tape) (r Y : Nat) (hr : r < 3) : ∃ t, steps t (UNW blank R r 1 Y) = some (LEA R r (Y + 1)) := by
  match r, hr with
  | 0, _ => exact ⟨_, (endA0 Y R).trans (by simp only [LEA, EAT]; rw [show Y + 1 = 1 + Y from Nat.add_comm _ _, rep_add 1 Y]; rfl)⟩
  | 1, _ => exact ⟨_, (endA1 Y R).trans (by simp only [LEA, EAT]; rw [show Y + 1 = 1 + Y from Nat.add_comm _ _, rep_add 1 Y]; rfl)⟩
  | 2, _ => exact ⟨_, (endA2 Y R).trans (by simp only [LEA, LE0]; rw [show Y + 1 = 1 + Y from Nat.add_comm _ _, rep_add 1 Y]; rfl)⟩

theorem endB (R : Tape) (X r Y : Nat) (hr : r < 3) : ∃ t, steps t (UNW blank R r (X + 3) Y) = some (LEB R X r (Y + 1)) := by
  match r, hr with
  | 0, _ => exact ⟨_, (endB0 X Y R).trans (by simp only [LEB, EAT]; rw [rot X, show Y + 1 = 1 + Y from Nat.add_comm _ _, rep_add 1 Y]; rfl)⟩
  | 1, _ => exact ⟨_, (endB1 X Y R).trans (by simp only [LEB, EAT]; rw [rot X, show Y + 1 = 1 + Y from Nat.add_comm _ _, rep_add 1 Y]; rfl)⟩
  | 2, _ => exact ⟨_, (endB2 X Y R).trans (by simp only [LEB, LE0]; rw [rot X, show Y + 1 = 1 + Y from Nat.add_comm _ _, rep_add 1 Y]; rfl)⟩

/-- **The unwinding ends a pass**, after a close (`a^1` in front). -/
theorem unw_endA (R : Tape) (k Y : Nat) : ∃ t, steps t (UNW blank R k 1 Y) = some (LEA R (k % 3) (Y + k / 3 + 1)) := by
  obtain ⟨t1, h1⟩ := unwsX1 blank R (k / 3) (k % 3) Y
  obtain ⟨t2, h2⟩ := endA R (k % 3) (Y + k / 3) (Nat.mod_lt _ (by omega))
  rw [show k % 3 + 3 * (k / 3) = k from Nat.mod_add_div k 3] at h1
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **The unwinding ends a pass**, after a conversion (`a^(X+3)` in front). -/
theorem unw_endB (R : Tape) (X k Y : Nat) : ∃ t, steps t (UNW blank R k (X + 3) Y) = some (LEB R X (k % 3) (Y + k / 3 + 1)) := by
  obtain ⟨t1, h1⟩ := unwinds blank R X (k / 3) (k % 3) Y
  obtain ⟨t2, h2⟩ := endB R X (k % 3) (Y + k / 3) (Nat.mod_lt _ (by omega))
  rw [show k % 3 + 3 * (k / 3) = k from Nat.mod_add_div k 3] at h1
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **A pass from an even head** `a^(2n+2)`, n = m+6: the b-block grows to y+n+q+3 with q = (n-4)/3. -/
theorem pass_even (R : Tape) (m y : Nat) : ∃ t,
    steps t (EAT blank R 0 (2 * m + 14) y) = some (LEA R ((m + 2) % 3) (y + m + 8 + (m + 2) / 3 + 1)) := by
  obtain ⟨t1, h1⟩ := eats blank R (m + 6) 0 1 y
  obtain ⟨t2, h2⟩ := close_round blank R m (y + (m + 6))
  obtain ⟨t3, h3⟩ := unw_endA R (m + 2) (y + (m + 6) + 2)
  rw [show 1 + 2 * (m + 6) + 1 = 2 * m + 14 by omega, show 0 + (m + 6) = m + 6 by omega] at h1
  rw [show y + (m + 6) + 2 = y + m + 8 by omega] at h3
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

/-- **A pass from an odd head** `a^(2n+1)`, n = m+7, when Y = y+n = 2Y'+4 is even: the segment `a^(z+3)` keeps
`a^(z+1)` behind a new block, and the new head comes from `a^(3Y'+10)`. -/
theorem pass_oddE (R : Tape) (m y Y z : Nat) (hY : y + m + 7 = 2 * Y + 4) : ∃ t,
    steps t (EAT blank (rep (z + 3) [true, false] R) 0 (2 * m + 15) y) =
      some (LEB (rep (z + 1) [true, false] R) (3 * Y + 7) ((m + 2) % 3) (1 + (m + 2) / 3 + 1)) := by
  obtain ⟨t1, h1⟩ := eats blank (rep (z + 3) [true, false] R) (m + 7) 0 0 y
  obtain ⟨t2, h2⟩ := convE_round blank R m Y z
  obtain ⟨t3, h3⟩ := unw_endB (rep (z + 1) [true, false] R) (3 * Y + 7) (m + 2) 1
  rw [show 0 + 2 * (m + 7) + 1 = 2 * m + 15 by omega, show 0 + (m + 7) = m + 7 by omega,
    show y + (m + 7) = 2 * Y + 4 by omega] at h1
  rw [show 3 * Y + 7 + 3 = 3 * Y + 10 by omega] at h3
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

/-- **A pass from an odd head** when Y = y+n = 2Y'+5 is odd: the segment `a^(z+3)` is absorbed and the next block
`b^(w+2)` gets q+2 more b's. -/
theorem pass_oddO (R : Tape) (m y Y z w : Nat) (hY : y + m + 7 = 2 * Y + 5) : ∃ t,
    steps t (EAT blank (rep (z + 3) [true, false] (cons false (cons true (cons false (rep (w + 2) [true, true, false] R))))) 0 (2 * m + 15) y) =
      some (LEB R (3 * Y + z + 11) ((m + 2) % 3) (w + 3 + (m + 2) / 3 + 1)) := by
  obtain ⟨t1, h1⟩ := eats blank (rep (z + 3) [true, false] (cons false (cons true (cons false (rep (w + 2) [true, true, false] R))))) (m + 7) 0 0 y
  obtain ⟨t2, h2⟩ := convO_round blank R m Y z w
  obtain ⟨t3, h3⟩ := unw_endB R (3 * Y + z + 11) (m + 2) (w + 3)
  rw [show 0 + 2 * (m + 7) + 1 = 2 * m + 15 by omega, show 0 + (m + 7) = m + 7 by omega,
    show y + (m + 7) = 2 * Y + 5 by omega] at h1
  rw [show 3 * Y + z + 11 + 3 = 3 * Y + z + 14 by omega] at h3
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

end H68492
