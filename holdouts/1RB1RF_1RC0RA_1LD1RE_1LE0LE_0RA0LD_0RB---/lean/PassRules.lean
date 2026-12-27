import Machine

/-! The two passes of 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---, each rule for every tape around the cells it
names. Every theorem is closed by `rfl`, by the crossing lemmas of `TM.Basic`, or by chaining those; `sweep` is one
whole sweep (left pass over a sea, the turn, and the carry back).

* Carry: A reads one of nine words, a complete prefix code. Five are rewritten and passed (`carry_*`), three turn the
  head round (`turn_*`), and `11` halts (`carry_11_halts`).
* Left pass: D on the second cell of a pair (`pair_*`), and E on a single cell (`e_one`, `e_zero`).
* Seas: the carry crosses `(01)^k` and the left pass crosses `(10)^k` (`carry_sea`, `left_sea`).

The same table started in state B is 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---, and started in state D it is the
mirror image of 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB. -/

namespace H75094

open TM

/-- Carry: `A> 01` becomes `10 A>`. -/
theorem carry_01 (L R : Tape) :
    steps 2 ⟨L, app [false, true] R, .A⟩ = some ⟨app [false, true] L, R, .A⟩ := rfl

/-- Carry: `A> 101` becomes `100 A>`. -/
theorem carry_101 (L R : Tape) :
    steps 3 ⟨L, app [true, false, true] R, .A⟩ = some ⟨app [false, false, true] L, R, .A⟩ := rfl

/-- Carry: `A> 1000` becomes `1010 A>`. -/
theorem carry_1000 (L R : Tape) :
    steps 8 ⟨L, app [true, false, false, false] R, .A⟩ = some ⟨app [false, true, false, true] L, R, .A⟩ := rfl

/-- Carry: `A> 0010` becomes `1110 A>`. -/
theorem carry_0010 (L R : Tape) :
    steps 4 ⟨L, app [false, false, true, false] R, .A⟩ = some ⟨app [false, true, true, true] L, R, .A⟩ := rfl

/-- Carry: `A> 10010` becomes `10110 A>`. -/
theorem carry_10010 (L R : Tape) :
    steps 5 ⟨L, app [true, false, false, true, false] R, .A⟩ = some ⟨app [false, true, true, false, true] L, R, .A⟩ := rfl

/-- Turn: `a A> 000` becomes `<D a 001` (the head on the cell before the word). -/
theorem turn_000 (a : Bool) (L R : Tape) :
    steps 5 ⟨cons a L, app [false, false, false] R, .A⟩ = some ⟨L, cons a (app [false, false, true] R), .D⟩ := rfl

/-- Turn: `a A> 0011` becomes `<E a 0000` (the head on the cell before the word). -/
theorem turn_0011 (a : Bool) (L R : Tape) :
    steps 7 ⟨cons a L, app [false, false, true, true] R, .A⟩ = some ⟨L, cons a (app [false, false, false, false] R), .E⟩ := rfl

/-- Turn: `a A> 10011` becomes `<D a 01000` (the head on the cell before the word). -/
theorem turn_10011 (a : Bool) (L R : Tape) :
    steps 9 ⟨cons a L, app [true, false, false, true, true] R, .A⟩ = some ⟨L, cons a (app [false, true, false, false, false] R), .D⟩ := rfl

/-- Carry: `A> 11` halts (A1 = 1RF, and F1 is the halting transition). -/
theorem carry_11_halts (L R : Tape) :
    ∃ c, steps 1 ⟨L, app [true, true] R, .A⟩ = some c ∧ step c = none :=
  ⟨_, rfl, rfl⟩

/-- Left pass: the pair `10` under D becomes `01`, D on the cell before it. -/
theorem pair_10 (a : Bool) (L R : Tape) :
    steps 2 ⟨cons true (cons a L), cons false R, .D⟩ = some ⟨L, cons a (app [false, true] R), .D⟩ := rfl

/-- Left pass: the pair `11` under D becomes `00`, D on the cell before it. -/
theorem pair_11 (a : Bool) (L R : Tape) :
    steps 2 ⟨cons true (cons a L), cons true R, .D⟩ = some ⟨L, cons a (app [false, false] R), .D⟩ := rfl

/-- Left pass: the pair `01` under D becomes `00` and ends the pass, A on its second cell. -/
theorem pair_01 (L R : Tape) :
    steps 2 ⟨cons false L, cons true R, .D⟩ = some ⟨cons false L, cons false R, .A⟩ := rfl

/-- Left pass: the pair `00` under D becomes `01` and ends the pass, A on its second cell. -/
theorem pair_00 (L R : Tape) :
    steps 2 ⟨cons false L, cons false R, .D⟩ = some ⟨cons false L, cons true R, .A⟩ := rfl

/-- E on a 1 writes 0 and hands to D one cell further left: the pair grid shifts by one cell. -/
theorem e_one (a : Bool) (L R : Tape) :
    steps 1 ⟨cons a L, cons true R, .E⟩ = some ⟨L, cons a (cons false R), .D⟩ := rfl

/-- E on a 0 starts the carry on the next cell. -/
theorem e_zero (L R : Tape) :
    steps 1 ⟨L, cons false R, .E⟩ = some ⟨cons false L, R, .A⟩ := rfl

/-- The carry crosses a shifted sea: `A> (01)^k` becomes `(10)^k A>`. -/
theorem carry_sea (k : Nat) (L R : Tape) :
    steps (k * 2) ⟨L, rep k [false, true] R, .A⟩ = some ⟨rep k [false, true] L, R, .A⟩ :=
  cross_r (δ := trans) (u := []) (w := [false, true]) (v := [false, true]) (fun _ _ => rfl) k L R

/-- The left pass crosses a sea: `(01)^k <D 0` becomes `<D 0 (01)^k`, that is `(10)^k` read one cell on becomes
`(01)^k`. -/
theorem left_sea (k : Nat) (L R : Tape) :
    steps (k * 2) ⟨rep k [true, false] L, cons false R, .D⟩ = some ⟨L, cons false (rep k [false, true] R), .D⟩ :=
  cross_l (δ := trans) (u := [false]) (w := [true, false]) (v := [false, true]) (fun _ _ => rfl) k L R

/-- One sweep moves the marker one pair to the right: `0 0 (10)^(k+1)` with D on the last cell becomes
`0 1 0 0 (10)^k` with A on the cell after it.  (Left pass over the sea, the turn at the marker pair `00`, the carry
word `101`, the carry over the shifted sea.) -/
theorem sweep (k : Nat) (L R : Tape) :
    steps ((k + 1) * 2 + (2 + (3 + k * 2))) ⟨rep (k + 1) [true, false] (cons false L), cons false R, .D⟩
      = some ⟨rep k [false, true] (app [false, false, true] (cons false L)), R, .A⟩ := by
  have h1 := left_sea (k + 1) (cons false L) R
  have h2 := pair_00 L (rep (k + 1) [false, true] R)
  have h3 := carry_101 (cons false L) (rep k [false, true] R)
  have h4 := carry_sea k (app [false, false, true] (cons false L)) R
  exact steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))

end H75094
