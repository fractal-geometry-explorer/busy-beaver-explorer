import Rules

/-!
# 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB: what decides an era change at the left end

When the counter has used up its reserve, one turn's leftward sweep reaches the left end of the tape. The sweep
runs across the leftmost run of ones in states D and A (`run_left`), so the state in which it reaches the
leftmost 1 is fixed by the parity of that run:

* `left_end_odd`: an odd run (`2n+1` ones left of the scanned 1): D reaches the leftmost 1 as A, A steps onto
  the blank cell as D, D writes 0 and moves on as F onto another blank cell, and F reading 0 is the halting
  transition. The machine halts.
* `left_end_even`: an even run: D reaches the leftmost 1 as D, A steps onto the blank cell and writes a 1:
  the tape grows by one cell and the run continues (in the observed era changes, the block of ones then becomes
  the next era's reserve).

Which case happens is decided by the counter's digits at that moment; `counter/README.md` records sampled
era changes of both kinds.
-/

namespace H6741

open TM

/-- An odd leftmost run: the sweep halts the machine at the left end. -/
theorem left_end_odd (n : Nat) (R : Tape) :
    steps (2 * n + 3) ⟨rep n [true, true] (cons true blank), cons true R, .D⟩ =
      some ⟨blank, cons false (cons false (cons true (cons true (rep n [true, true] R)))), .F⟩ := by
  have h0 := run_left n (cons true blank) R
  have h1 : steps 3 ⟨cons true blank, cons true (rep n [true, true] R), .D⟩ =
      some ⟨blank, cons false (cons false (cons true (cons true (rep n [true, true] R)))), .F⟩ := rfl
  exact steps_congr trans (a := 2 * n + 3) rfl (steps_seq trans h0 h1)

/-- After `left_end_odd` the machine is in state F reading 0: it has halted. -/
theorem left_end_odd_halts (n : Nat) (R : Tape) :
    steps (2 * n + 4) ⟨rep n [true, true] (cons true blank), cons true R, .D⟩ = none :=
  steps_halt trans (left_end_odd n R) rfl 0

/-- An even leftmost run: the sweep writes a 1 on the blank cell left of the tape and turns right in state B. -/
theorem left_end_even (n : Nat) (R : Tape) :
    steps (2 * n + 2) ⟨rep n [true, true] blank, cons true R, .D⟩ =
      some ⟨cons true blank, cons true (rep n [true, true] R), .B⟩ := by
  have h0 := run_left n blank R
  have h1 : steps 2 ⟨blank, cons true (rep n [true, true] R), .D⟩ =
      some ⟨cons true blank, cons true (rep n [true, true] R), .B⟩ := rfl
  exact steps_congr trans (a := 2 * n + 2) rfl (steps_seq trans h0 h1)

end H6741
