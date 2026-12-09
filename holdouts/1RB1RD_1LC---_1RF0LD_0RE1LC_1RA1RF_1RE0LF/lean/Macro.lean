import Machine

/-!
# 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF: the token rules

The tape is read as tokens (see the README, "Decode"): closed solid blocks `1^a` separated by single 0s on the left of
the head, the active block `1^cb` next to the head, and on the right the zero runs between consecutive 1s.  Every
phase of the macro model (`py/macro.py`, `c/macro.c`) is one theorem below, for all lengths and all surrounding tapes;
the left stream is written nearest cell first (`t` = 1, `f` = 0).

* `ls_one`, `ls_odd`, `ls_even` : a left sweep `LS(n)` (state C on the last 1 of `n` ones, a 1 to its right).
* `fs_ones`, `fs_two`, `fs_four`, `fs_zero` (`fs_three` halts) : F at the start of a zero run.
* `ds_zero`, `ds_pos`, `e_one` : D at the start of a run; E on a 1.
* `es_one`, `es_three` (`es_two` halts) : E on a 0.
* `fs_three_halts`, `es_two_halts` : the only ways to reach the halting transition B1 from these phases.
-/

namespace H139327

open TM

local notation "t" => true
local notation "f" => false

/-! ## Left sweeps -/

/-- C and D cross `11` to the left, leaving `10`. -/
theorem cd_cross (k : Nat) (L R : Tape) :
    steps (k * 2) ⟨rep k [t, t] L, app [t] R, .C⟩ = some ⟨L, app [t] (rep k [t, f] R), .C⟩ :=
  cross_l trans (s := 2) (q := .C) (u := [t]) (w := [t, t]) (v := [t, f]) (fun _ _ => rfl) k L R

/-- E and F cross `10` to the right, leaving `11`. -/
theorem ef_cross (k : Nat) (L R : Tape) :
    steps (k * 2) ⟨L, rep k [t, f] R, .E⟩ = some ⟨rep k [t, t] L, R, .E⟩ := by
  have h := cross_r trans (s := 2) (q := .E) (u := []) (w := [t, f]) (v := [t, t]) (fun _ _ => rfl) k L R
  simpa using h

/-- F crosses `01` to the right (the runs of length 1 inside an alternating group), leaving `11`. -/
theorem fs_ones (j : Nat) (L R : Tape) :
    steps (j * 2) ⟨L, rep j [f, t] R, .F⟩ = some ⟨rep j [t, t] L, R, .F⟩ := by
  have h := cross_r trans (s := 2) (q := .F) (u := []) (w := [f, t]) (v := [t, t]) (fun _ _ => rfl) j L R
  simpa using h

/-- F erases 1s to the left. -/
theorem f_erase (c : Nat) (L R : Tape) :
    steps (c * 1) ⟨rep c [t] L, app [t] R, .F⟩ = some ⟨L, app [t] (rep c [f] R), .F⟩ :=
  cross_l trans (s := 1) (q := .F) (u := [t]) (w := [t]) (v := [f]) (fun _ _ => rfl) c L R

/-- `LS(1)`: one 1 left of nothing: `0 C>1 1 R` becomes `0 1 1 D>R` in 4 steps. -/
theorem ls_one (L R : Tape) :
    steps 4 ⟨cons f L, cons t (cons t R), .C⟩ = some ⟨cons t (cons t (cons f L)), R, .D⟩ := rfl

/-- `LS(n)`, `n = 2k+3` odd: `0 1^(n-1) C>1 1 R` becomes `0 11 0 1^(n-2) F>R` in `2n+2` steps
(the active block splits off a closed block `11`). -/
theorem ls_odd (k : Nat) (L R : Tape) :
    steps (4 * k + 8) ⟨rep (k + 1) [t, t] (cons f L), cons t (cons t R), .C⟩ =
      some ⟨cons t (rep k [t, t] (cons f (cons t (cons t (cons f L))))), R, .F⟩ := by
  have h1 := cd_cross (k + 1) (cons f L) (cons t R)
  -- C>1 over 0 | D reads the 0 | E A D | E F crossing | E on the last 1
  have h2 : steps 5 ⟨cons f L, app [t] (rep (k + 1) [t, f] (cons t R)), .C⟩ =
      some ⟨cons f (cons t (cons t (cons f L))), rep k [t, f] (cons t R), .E⟩ := rfl
  have h3 := ef_cross k (cons f (cons t (cons t (cons f L)))) (cons t R)
  have h4 : steps 1 ⟨rep k [t, t] (cons f (cons t (cons t (cons f L)))), cons t R, .E⟩ =
      some ⟨cons t (rep k [t, t] (cons f (cons t (cons t (cons f L))))), R, .F⟩ := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4)

/-- `LS(n)`, `n = 2k+2` even: `0 1^b 0 1^a 0 1^(n-1) C>1 1 R` becomes `0 1^(b+2) C>1 1 0^a (10)^k 1 R` in `n+a+7` steps:
the block `a` is erased, the block `b` grows by 3 and becomes the new active block (`LS(b+3)`), and the old active
block is left on the right in alternating form. -/
theorem ls_even (k a b : Nat) (L R : Tape) :
    steps (2 * k + a + 9) ⟨rep k [t, t] (cons t (cons f (rep a [t] (cons f (rep b [t] (cons f L)))))), cons t (cons t R), .C⟩ =
      some ⟨cons t (cons t (rep b [t] (cons f L))), cons t (cons t (rep a [f] (rep k [t, f] (cons t R)))), .C⟩ := by
  have h1 := cd_cross k (cons t (cons f (rep a [t] (cons f (rep b [t] (cons f L)))))) (cons t R)
  -- C writes 0 on the last of the odd ones, D, C reads the separator (1RF), F erases back onto it
  have h2 : steps 4 ⟨cons t (cons f (rep a [t] (cons f (rep b [t] (cons f L))))), app [t] (rep k [t, f] (cons t R)), .C⟩ =
      some ⟨rep a [t] (cons f (rep b [t] (cons f L))), app [t] (app [f, f] (rep k [t, f] (cons t R))), .F⟩ := rfl
  have h3 := f_erase a (cons f (rep b [t] (cons f L))) (app [f, f] (rep k [t, f] (cons t R)))
  have hr : rep a [f] (app [f, f] (rep k [t, f] (cons t R))) = app [f, f] (rep a [f] (rep k [t, f] (cons t R))) :=
    (rep_rotate a [f, f] [f] [f] rfl _).symm
  -- F erases the last 1, writes the separator (1RE), E and A fill, B writes the next cell and turns: C
  have h4 : steps 5 ⟨cons f (rep b [t] (cons f L)), app [t] (app [f, f] (rep a [f] (rep k [t, f] (cons t R)))), .F⟩ =
      some ⟨cons t (cons t (rep b [t] (cons f L))), cons t (cons t (rep a [f] (rep k [t, f] (cons t R)))), .C⟩ := rfl
  rw [hr] at h3
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4)

/-! ## The right scan -/

/-- F at a run of 2: `F>0 0 1 R` becomes `1 1 1 D>R` (the run becomes a separator one cell further right). -/
theorem fs_two (L R : Tape) :
    steps 3 ⟨L, app [f, f, t] R, .F⟩ = some ⟨app [t, t, t] L, R, .D⟩ := rfl

/-- F at a run of 3 reaches B on a 1, the halting transition. -/
theorem fs_three (L R : Tape) :
    steps 3 ⟨L, app [f, f, f, t] R, .F⟩ = some ⟨app [t, t, t] L, cons t R, .B⟩ := rfl

/-- F at a run of at least 4: `F>0000 R` becomes `111 C>1 1 R`, a left sweep `LS(cb+3)`. -/
theorem fs_four (L R : Tape) :
    steps 4 ⟨L, app [f, f, f, f] R, .F⟩ = some ⟨app [t, t] L, app [t, t] R, .C⟩ := rfl

/-- F on a 1 (a run of 0): it erases the active block `1^c` and the 1, writes the separator and leaves E on a 0:
`0 1^c F>1 R` becomes `1 E>0^(c+1) R` in `c+2` steps. -/
theorem fs_zero (c : Nat) (L R : Tape) :
    steps (c + 2) ⟨rep c [t] (cons f L), cons t R, .F⟩ = some ⟨cons t L, rep (c + 1) [f] R, .E⟩ := by
  have h1 : steps 1 ⟨rep c [t] (cons f L), cons t R, .F⟩ = some ⟨tail (rep c [t] (cons f L)), cons (rep c [t] (cons f L) 0) (cons f R), .F⟩ := rfl
  cases c with
  | zero =>
    show steps 2 ⟨cons f L, cons t R, .F⟩ = some ⟨cons t L, cons f R, .E⟩
    rfl
  | succ c =>
    have h2 := f_erase (c + 1) (cons f L) (app [f] R)
    have h2' : steps ((c + 1) * 1) ⟨rep (c + 1) [t] (cons f L), app [t] R, .F⟩ = some ⟨cons f L, app [t] (rep (c + 1) [f] R), .F⟩ := by
      have := f_erase (c + 1) (cons f L) R; exact this
    have h3 : steps 2 ⟨cons f L, app [t] (rep (c + 1) [f] R), .F⟩ = some ⟨cons t L, app [f] (rep (c + 1) [f] R), .E⟩ := rfl
    have e : app [f] (rep (c + 1) [f] R) = rep (c + 1 + 1) [f] R := rfl
    rw [e] at h3
    exact steps_congr trans (by omega) (steps_seq trans h2' h3)

/-- D at a run of 0 (on a 1): `1 D>1 R` becomes `C>1 1 R`, a left sweep. -/
theorem ds_zero (L R : Tape) :
    steps 1 ⟨cons t L, cons t R, .D⟩ = some ⟨L, cons t (cons t R), .C⟩ := rfl

/-- D at a run of at least 1 keeps the 0 as a separator: `D>0 R` becomes `0 E>R`. -/
theorem ds_pos (L R : Tape) :
    steps 1 ⟨L, cons f R, .D⟩ = some ⟨cons f L, R, .E⟩ := rfl

/-- E on a 1 moves on in F. -/
theorem e_one (L R : Tape) :
    steps 1 ⟨L, cons t R, .E⟩ = some ⟨cons t L, R, .F⟩ := rfl

/-- E at a run of 1: `E>0 1 R` becomes `1 1 D>R`. -/
theorem es_one (L R : Tape) :
    steps 2 ⟨L, app [f, t] R, .E⟩ = some ⟨app [t, t] L, R, .D⟩ := rfl

/-- E at a run of 2 reaches B on a 1, the halting transition. -/
theorem es_two (L R : Tape) :
    steps 2 ⟨L, app [f, f, t] R, .E⟩ = some ⟨app [t, t] L, cons t R, .B⟩ := rfl

/-- E at a run of at least 3: `E>000 R` becomes `1 C>1 1 R`, a left sweep `LS(cb+2)`. -/
theorem es_three (L R : Tape) :
    steps 3 ⟨L, app [f, f, f] R, .E⟩ = some ⟨app [t] L, app [t, t] R, .C⟩ := rfl

/-- B on a 1 is the halting configuration. -/
theorem b_one_halts (L R : Tape) : step ⟨L, cons t R, .B⟩ = none := rfl

theorem fs_three_halts (L R : Tape) : step ⟨app [t, t, t] L, cons t R, .B⟩ = none := rfl
theorem es_two_halts (L R : Tape) : step ⟨app [t, t] L, cons t R, .B⟩ = none := rfl

end H139327
