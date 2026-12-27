import PassRules

/-! The counter tick of 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---, for every number of digits passed.

At a marker turn E reads 0 and the cells after it are `1 (01)^(w+1)` and digits on the pair grid: `00 01`, `00 11`,
`00 10` for the values 0, 1, 2, each after a sea `(01)^k`.  One tick is: the carry passes every leading digit of
value 2, adds one to the next digit, and the left pass comes back to the marker, which has moved one pair right.
`tick_zero` and `tick_one` say that the result is the base-3 increment: the passed digits are 0 again, the turn
digit is one more, the main sea is one pair shorter, the left side has gained `10`, and nothing else has changed.
The tape left of the marker (`L`) and right of the turn digit (`R`) is arbitrary, and so are all sea widths, zero
included.  Step counts are not tracked here (`Reach`). -/

namespace H75094

open TM

/-- Some number of steps leads from `c` to `c'`. -/
def Reach (c c' : Cfg St) : Prop := ∃ n, steps n c = some c'

theorem Reach.of {n : Nat} {c c' : Cfg St} (h : steps n c = some c') : Reach c c' := ⟨n, h⟩

theorem Reach.trans {a b c : Cfg St} (h₁ : Reach a b) (h₂ : Reach b c) : Reach a c := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨n + m, steps_seq H75094.trans hn hm⟩

/-- Digits of value 2 on the right, before the carry: for each sea width `w`, `(01)^w 00 10`. -/
def twos : List Nat → Tape → Tape
  | [], R => R
  | w :: ws, R => rep w [false, true] (app [false, false, true, false] (twos ws R))

/-- The same digits after the left pass: value 0, `(01)^w 00 01`. -/
def zeros : List Nat → Tape → Tape
  | [], R => R
  | w :: ws, R => rep w [false, true] (app [false, false, false, true] (zeros ws R))

/-- What the carry leaves on the left of a passed digit list, read from the head leftwards and without the cell
next to the head (which is always 0): for each digit, `(10)^w 11 10` in tape order. -/
def passed : List Nat → Tape → Tape
  | [], L => L
  | w :: ws, L => passed ws (app [true, true, true, false] (rep w [true, false] L))

/-- `0 (01)^w` read leftwards is `(10)^w 0`. -/
theorem sea_shift (w : Nat) (L : Tape) :
    rep w [false, true] (cons false L) = cons false (rep w [true, false] L) :=
  (rep_rotate w [false] [true, false] [false, true] rfl L).symm

/-- The carry passes a list of digits of value 2. -/
theorem carry_twos (ws : List Nat) (L R : Tape) :
    Reach ⟨cons false L, twos ws R, .A⟩ ⟨cons false (passed ws L), R, .A⟩ := by
  induction ws generalizing L with
  | nil => exact ⟨0, rfl⟩
  | cons w ws ih =>
    have h1 := carry_sea w (cons false L) (app [false, false, true, false] (twos ws R))
    rw [sea_shift] at h1
    have h2 := carry_0010 (cons false (rep w [true, false] L)) (twos ws R)
    exact (Reach.of h1).trans ((Reach.of h2).trans (ih _))

/-- Left pass: the remains `11 10` of a passed digit become `00 01`. -/
theorem back_wall (L R : Tape) :
    steps 4 ⟨app [true, true, true, false] L, cons false R, .D⟩
      = some ⟨L, cons false (app [false, false, false, true] R), .D⟩ := rfl

/-- The left pass comes back over a passed digit list and leaves digits of value 0. -/
theorem back_passed (ws : List Nat) (L R : Tape) :
    Reach ⟨passed ws L, cons false R, .D⟩ ⟨L, cons false (zeros ws R), .D⟩ := by
  induction ws generalizing L R with
  | nil => exact ⟨0, rfl⟩
  | cons w ws ih =>
    have h1 := ih (app [true, true, true, false] (rep w [true, false] L)) R
    have h2 := back_wall (rep w [true, false] L) (zeros ws R)
    have h3 := left_sea w L (app [false, false, false, true] (zeros ws R))
    exact h1.trans ((Reach.of h2).trans (Reach.of h3))

/-- From the marker turn to the turn digit: E reads 0, the carry reads `101`, passes the digits `ws` of value 2
and the sea `u` before the turn digit. -/
theorem tick_out (ws : List Nat) (u : Nat) (L W : Tape) :
    Reach ⟨L, cons false (app [true, false, true] (twos ws (rep u [false, true] W))), .E⟩
      ⟨cons false (rep u [true, false] (passed ws (app [false, true, false] L))), W, .A⟩ := by
  have h1 := e_zero L (app [true, false, true] (twos ws (rep u [false, true] W)))
  have h2 := carry_101 (cons false L) (twos ws (rep u [false, true] W))
  have h3 := carry_twos ws (app [false, true, false] L) (rep u [false, true] W)
  have h4 := carry_sea u (cons false (passed ws (app [false, true, false] L))) W
  rw [sea_shift] at h4
  exact (Reach.of h1).trans ((Reach.of h2).trans (h3.trans (Reach.of h4)))

/-- From the turn digit back to the marker: the left pass crosses the sea `u` and the passed digits, and ends on
the marker pair `00`, which becomes `01`; E then reads 0 one pair right of where it started. -/
theorem tick_back (ws : List Nat) (u : Nat) (L T : Tape) :
    Reach ⟨rep u [true, false] (passed ws (app [false, true, false] L)), cons false T, .D⟩
      ⟨cons true (cons false L), cons false (cons true (zeros ws (rep u [false, true] T))), .E⟩ := by
  have h1 := left_sea u (passed ws (app [false, true, false] L)) T
  have h2 := back_passed ws (app [false, true, false] L) (rep u [false, true] T)
  have h3 : steps 1 ⟨app [false, true, false] L, cons false (zeros ws (rep u [false, true] T)), .D⟩
      = some ⟨cons true (cons false L), cons false (cons true (zeros ws (rep u [false, true] T))), .E⟩ := rfl
  exact (Reach.of h1).trans (h2.trans (Reach.of h3))

/-- The tick when the first digit that is not 2 has value 0: it becomes 1, the digits before it become 0. -/
theorem tick_zero (ws : List Nat) (u : Nat) (L R : Tape) :
    Reach ⟨L, cons false (app [true, false, true] (twos ws (rep u [false, true] (app [false, false, false, true] R)))), .E⟩
      ⟨cons true (cons false L),
        cons false (cons true (zeros ws (rep u [false, true] (app [false, false, true, true] R)))), .E⟩ := by
  have h1 := tick_out ws u L (app [false, false, false, true] R)
  have h2 := turn_000 false (rep u [true, false] (passed ws (app [false, true, false] L))) (cons true R)
  have h3 := tick_back ws u L (app [false, false, true, true] R)
  exact h1.trans ((Reach.of h2).trans h3)

/-- The tick when the first digit that is not 2 has value 1: it becomes 2, the digits before it become 0.  (The
carry word `0011` turns the head in E on a 0, which starts a second carry on the half-done digit `00 00`.) -/
theorem tick_one (ws : List Nat) (u : Nat) (L R : Tape) :
    Reach ⟨L, cons false (app [true, false, true] (twos ws (rep u [false, true] (app [false, false, true, true] R)))), .E⟩
      ⟨cons true (cons false L),
        cons false (cons true (zeros ws (rep u [false, true] (app [false, false, true, false] R)))), .E⟩ := by
  have h1 := tick_out ws u L (app [false, false, true, true] R)
  have h2 := turn_0011 false (rep u [true, false] (passed ws (app [false, true, false] L))) R
  have h3 := e_zero (rep u [true, false] (passed ws (app [false, true, false] L))) (app [false, false, false, false] R)
  have h4 := turn_000 false (rep u [true, false] (passed ws (app [false, true, false] L))) (cons false R)
  have h5 := tick_back ws u L (app [false, false, true, false] R)
  exact h1.trans ((Reach.of h2).trans ((Reach.of h3).trans ((Reach.of h4).trans h5)))

end H75094
