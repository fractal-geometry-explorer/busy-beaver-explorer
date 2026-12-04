import Machine
import Rules
import Macro

/-!
# Phases in which the first level runs out

Write `L1` for the level after the front, `(110)^a 11 (100)^b` in the words of `Macro.lean` (`lv a (b - 1)` when
`b >= 1`, `lz a` when `b = 0`).  A phase that ends while `L1` still has two or more `100` just ticks it
(`cleanA`, `cleanB`, `cleanC`).  When `L1` has 0 or 1 `100` left, the phase end resets it instead: its `a` words
`110` become `100`, it starts again from `(110)^6` (b = 0) or `(110)^2` (b = 1), and the level after it ticks.
The residues shift: `y ≡ 1 (mod 3)` gives a clean phase `(p, y) ↦ (p + 2, (4y − 4)/3)` (`resetD0`, `resetD1`),
`y ≡ 2` the usual `(p + 2, (4y − 2)/3)` (`resetB0`, `resetB1`), and `y ≡ 0` starts the `y ≡ 1` regime (`resetA0`,
`resetA1`, ending in `cfgOne` like `cleanC`).  The six phase ends are `r2b0` ... `r0b1` of `Rules.lean`.
-/

namespace H112769
set_option linter.unusedSimpArgs false
open TM

/-- A level with no `100`: `(110)^a 11` in front of `R`. -/
def lz (a : Nat) (R : Tape) : Tape := rep a W (cons true (cons true R))

/-- `10 (010)^n 0 = (100)^(n+1)`. -/
theorem rotV (n : Nat) (S : Tape) :
    cons true (cons false (rep n [false, true, false] (cons false S))) = rep (n + 1) V S := by
  have h := rep_rotate n [true, false] [false, true, false] V rfl (cons false S)
  rw [← rep_app_comm]
  exact h

/-! Normal form for the tape equalities: constant parts of a repeat are moved to its inner end. -/

theorem nf_succ (n : Nat) (w : List Bool) (s : Tape) : rep (n + 1) w s = rep n w (app w s) :=
  (rep_app_comm n w s).symm
theorem nf_W (n : Nat) (s : Tape) :
    cons true (cons true (cons false (rep n [true, true, false] s))) =
      rep n [true, true, false] (cons true (cons true (cons false s))) :=
  rep_rotate n [true, true, false] [true, true, false] [true, true, false] rfl s
theorem nf_V (n : Nat) (s : Tape) :
    cons true (cons false (cons false (rep n [true, false, false] s))) =
      rep n [true, false, false] (cons true (cons false (cons false s))) :=
  rep_rotate n [true, false, false] [true, false, false] [true, false, false] rfl s
theorem nf_app3 (a b c : Bool) (s : Tape) : app [a, b, c] s = cons a (cons b (cons c s)) := rfl
theorem nf_zero (w : List Bool) (s : Tape) : rep 0 w s = s := rfl

/-- Phase end with two `100` left when the first level `lz` has run out of `100`: it resets to `(110)^6`, its other `110`s become `100`s, and the level after it ticks (`r2b0` of `Rules.lean`). -/
theorem endR2b0 (p u w x z : Nat) (R : Tape) :
    steps (24 * p + 16 * u + 40 * x + 8 * z + 521)
      (cfg p (lv (x + 2) 2 (lz (z + 8) (lv (u + 2) (w + 2) R)))) =
      some (cfg (p + 2) (lv 0 (x + 4) (lv 6 (z + 2) (lv (u + 4) w R)))) := by
  have h := r2b0 p u w x z R
  rw [rot (u + 1), rot p, rotV (z + 2)] at h
  simp only [cfg, cfgOne, lv, lz, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at h ⊢
  exact h

/-- Phase end with two `100` left when the first level has one `100` left: it resets to `(110)^2` (`r2b1`). -/
theorem endR2b1 (p u w x z : Nat) (R : Tape) :
    steps (24 * p + 16 * u + 40 * x + 16 * z + 401)
      (cfg p (lv (x + 2) 2 (lv (z + 2) 0 (lv (u + 2) (w + 2) R)))) =
      some (cfg (p + 2) (lv 0 (x + 4) (lv 2 (z + 1) (lv (u + 4) w R)))) := by
  have h := r2b1 p u w x z R
  rw [rot (u + 1), rot p] at h
  simp only [cfg, cfgOne, lv, lz, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at h ⊢
  exact h

/-- Phase end with one `100` left and the first level out of `100`: a clean phase end, not the `y ≡ 1` regime (`r1b0`). -/
theorem endR1b0 (p u w x z : Nat) (R : Tape) :
    steps (16 * p + 16 * u + 32 * x + 8 * z + 438)
      (cfg p (lv (x + 2) 1 (lz (z + 8) (lv (u + 2) (w + 2) R)))) =
      some (cfg (p + 2) (lv 0 (x + 2) (lv 6 (z + 2) (lv (u + 4) w R)))) := by
  have h := r1b0 p u w x z R
  rw [rot (u + 1), rot p, rotV (z + 2)] at h
  simp only [cfg, cfgOne, lv, lz, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at h ⊢
  exact h

/-- Phase end with one `100` left and one `100` in the first level: a clean phase end (`r1b1`). -/
theorem endR1b1 (p u w x z : Nat) (R : Tape) :
    steps (16 * p + 16 * u + 32 * x + 16 * z + 318)
      (cfg p (lv (x + 2) 1 (lv (z + 2) 0 (lv (u + 2) (w + 2) R)))) =
      some (cfg (p + 2) (lv 0 (x + 2) (lv 2 (z + 1) (lv (u + 4) w R)))) := by
  have h := r1b1 p u w x z R
  rw [rot (u + 1), rot p] at h
  simp only [cfg, cfgOne, lv, lz, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at h ⊢
  exact h

/-- Phase end with no `100` left and the first level out of `100`: the `y ≡ 1` regime starts (`r0b0`). -/
theorem endR0b0 (p u w x z : Nat) (R : Tape) :
    steps (8 * p + 16 * u + 24 * x + 8 * z + 363)
      (cfg p (lv (x + 2) 0 (lz (z + 8) (lv (u + 2) (w + 2) R)))) =
      some (cfgOne p (x + 2) (lv 6 (z + 2) (lv (u + 4) w R))) := by
  have h := r0b0 p u w x z R
  rw [rot (u + 1), rotV (z + 2)] at h
  simp only [cfg, cfgOne, lv, lz, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at h ⊢
  exact h

/-- Phase end with no `100` left and one `100` in the first level: the `y ≡ 1` regime starts (`r0b1`). -/
theorem endR0b1 (p u w x z : Nat) (R : Tape) :
    steps (8 * p + 16 * u + 24 * x + 16 * z + 243)
      (cfg p (lv (x + 2) 0 (lv (z + 2) 0 (lv (u + 2) (w + 2) R)))) =
      some (cfgOne p (x + 2) (lv 2 (z + 1) (lv (u + 4) w R))) := by
  have h := r0b1 p u w x z R
  rw [rot (u + 1)] at h
  simp only [cfg, cfgOne, lv, lz, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at h ⊢
  exact h

/-- A phase on `y = 3(k + 1) + 2` whose first level has run out: `(p, y) ↦ (p + 2, (4y − 2)/3)` as in `cleanB`, the first level `(110)^(z+8) 11` becomes `(110)^6 11100 (100)^(z+2)` and the second level ticks. -/
theorem resetB0 (p k u w z : Nat) (R : Tape) :
    steps (pst p 0 (k + 1) + (24 * p + 16 * u + 40 * (4 * k + 2) + 8 * z + 521))
      (cfg p (lv 0 (3 * (k + 1) + 2) (lz (z + 8) (lv (u + 2) (w + 2) R)))) =
      some (cfg (p + 2) (lv 0 (4 * (k + 1) + 2) (lv 6 (z + 2) (lv (u + 4) w R)))) := by
  have h1 := phase p 0 (k + 1) 2 (lz (z + 8) (lv (u + 2) (w + 2) R))
  rw [show 0 + 4 * (k + 1) = 4 * k + 2 + 2 by omega] at h1
  have h2 := endR2b0 p u w (4 * k + 2) z R
  rw [show 4 * k + 2 + 4 = 4 * (k + 1) + 2 by omega] at h2
  exact steps_seq trans h1 h2

/-- The same with one `100` left in the first level: it becomes `(110)^2 11100 (100)^(z+1)`. -/
theorem resetB1 (p k u w z : Nat) (R : Tape) :
    steps (pst p 0 (k + 1) + (24 * p + 16 * u + 40 * (4 * k + 2) + 16 * z + 401))
      (cfg p (lv 0 (3 * (k + 1) + 2) (lv (z + 2) 0 (lv (u + 2) (w + 2) R)))) =
      some (cfg (p + 2) (lv 0 (4 * (k + 1) + 2) (lv 2 (z + 1) (lv (u + 4) w R)))) := by
  have h1 := phase p 0 (k + 1) 2 (lv (z + 2) 0 (lv (u + 2) (w + 2) R))
  rw [show 0 + 4 * (k + 1) = 4 * k + 2 + 2 by omega] at h1
  have h2 := endR2b1 p u w (4 * k + 2) z R
  rw [show 4 * k + 2 + 4 = 4 * (k + 1) + 2 by omega] at h2
  exact steps_seq trans h1 h2

/-- A phase on `y = 3(k + 1) + 1` whose first level has run out: no `y ≡ 1` regime, but `(p, y) ↦ (p + 2, (4y − 4)/3)`. -/
theorem resetD0 (p k u w z : Nat) (R : Tape) :
    steps (pst p 0 (k + 1) + (16 * p + 16 * u + 32 * (4 * k + 2) + 8 * z + 438))
      (cfg p (lv 0 (3 * (k + 1) + 1) (lz (z + 8) (lv (u + 2) (w + 2) R)))) =
      some (cfg (p + 2) (lv 0 (4 * (k + 1)) (lv 6 (z + 2) (lv (u + 4) w R)))) := by
  have h1 := phase p 0 (k + 1) 1 (lz (z + 8) (lv (u + 2) (w + 2) R))
  rw [show 0 + 4 * (k + 1) = 4 * k + 2 + 2 by omega] at h1
  have h2 := endR1b0 p u w (4 * k + 2) z R
  rw [show 4 * k + 2 + 2 = 4 * (k + 1) by omega] at h2
  exact steps_seq trans h1 h2

/-- The same with one `100` left in the first level. -/
theorem resetD1 (p k u w z : Nat) (R : Tape) :
    steps (pst p 0 (k + 1) + (16 * p + 16 * u + 32 * (4 * k + 2) + 16 * z + 318))
      (cfg p (lv 0 (3 * (k + 1) + 1) (lv (z + 2) 0 (lv (u + 2) (w + 2) R)))) =
      some (cfg (p + 2) (lv 0 (4 * (k + 1)) (lv 2 (z + 1) (lv (u + 4) w R)))) := by
  have h1 := phase p 0 (k + 1) 1 (lv (z + 2) 0 (lv (u + 2) (w + 2) R))
  rw [show 0 + 4 * (k + 1) = 4 * k + 2 + 2 by omega] at h1
  have h2 := endR1b1 p u w (4 * k + 2) z R
  rw [show 4 * k + 2 + 2 = 4 * (k + 1) by omega] at h2
  exact steps_seq trans h1 h2

/-- A phase on `y = 3(k + 1)` whose first level has run out: the `y ≡ 1` regime starts (as `cleanC` for `y ≡ 1`). -/
theorem resetA0 (p k u w z : Nat) (R : Tape) :
    steps (pst p 0 (k + 1) + (8 * p + 16 * u + 24 * (4 * k + 2) + 8 * z + 363))
      (cfg p (lv 0 (3 * (k + 1)) (lz (z + 8) (lv (u + 2) (w + 2) R)))) =
      some (cfgOne p (4 * k + 4) (lv 6 (z + 2) (lv (u + 4) w R))) := by
  have h1 := phase p 0 (k + 1) 0 (lz (z + 8) (lv (u + 2) (w + 2) R))
  rw [show 0 + 4 * (k + 1) = 4 * k + 2 + 2 by omega, show 3 * (k + 1) + 0 = 3 * (k + 1) by omega] at h1
  have h2 := endR0b0 p u w (4 * k + 2) z R
  rw [show 4 * k + 2 + 2 = 4 * k + 4 by omega] at h2
  exact steps_seq trans h1 h2

/-- The same with one `100` left in the first level. -/
theorem resetA1 (p k u w z : Nat) (R : Tape) :
    steps (pst p 0 (k + 1) + (8 * p + 16 * u + 24 * (4 * k + 2) + 16 * z + 243))
      (cfg p (lv 0 (3 * (k + 1)) (lv (z + 2) 0 (lv (u + 2) (w + 2) R)))) =
      some (cfgOne p (4 * k + 4) (lv 2 (z + 1) (lv (u + 4) w R))) := by
  have h1 := phase p 0 (k + 1) 0 (lv (z + 2) 0 (lv (u + 2) (w + 2) R))
  rw [show 0 + 4 * (k + 1) = 4 * k + 2 + 2 by omega, show 3 * (k + 1) + 0 = 3 * (k + 1) by omega] at h1
  have h2 := endR0b1 p u w (4 * k + 2) z R
  rw [show 4 * k + 2 + 2 = 4 * k + 4 by omega] at h2
  exact steps_seq trans h1 h2
end H112769
