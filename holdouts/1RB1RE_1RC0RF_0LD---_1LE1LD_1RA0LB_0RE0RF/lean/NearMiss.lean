import Machine

/-!
# 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF: the two near misses at the scar

A halt needs E, moving right, to read `0 0 0 1` (`pre_halt`, `HaltRoute.lean`).  In the runs of PR 93's engine
(all four starts of the table, see the README section *The left-end clusters*), E reads `0 0` followed by a 1
only at one place: the *scar* `0 1 1 1 0 1 1 0 1` that a raw stretch of the engine (S1 or S6, A carrying across a
long block of 1s) leaves at the left end of the engine's tape.  When the head comes back to the scar, the block
above it has been used up in one of two ways, depending on its length mod 3, and the head meets either

* `0 | 0 1 1 1 0 1 1 0 1` (length ≡ 2 mod 3; the F1 event, where PR 93's own machine halts), or
* `1 0 | 0 1 1 0 1 1 0 1` (length ≡ 1 mod 3; the scar's `1 1 1` has already been rewritten to `1 0 1` by the
  macro rules).

Both runs below hold for every tape around them.  In both, E reads `0 0` and then A reaches B on a 1 (trace
`E0 A0 B1`): one 0 short of the halt.  Both end with E reading the first cell after the scar, the scar
rewritten.  They are proved by evaluation (kernel).
-/

namespace H50436

open TM

/-- The F1 event (block length ≡ 2 mod 3): E meets one 0 and then the scar.  Trace
    `E0 A0 B1 F1 F1 F0 E1 B0 C0 D1 D0 E0 A1 E1 B1 F0 E0 A1 E0 A1`: B reads the scar's first 1. -/
theorem f1_event_scar (X Y : Tape) :
    steps 20 ⟨app [true] X, app [false, false, true, true, true, false, true, true, false, true] Y, .E⟩ =
      some ⟨app [true, true, true, true, false, false, true, false, true, true, true] X, Y, .E⟩ := rfl

/-- The other return (block length ≡ 1 mod 3): E meets `1 0` and then the rewritten scar.  Trace
    `E1 B1 F0 E0 A0 B1 F1 F0 E1 B0 C0 D1 D0 E0 A1 E1 B1 F0 E0 A1 E0 A1`: again E0 A0 and B on a 1. -/
theorem mod3_one_scar (X Y : Tape) :
    steps 22 ⟨app [true] X, app [true, false, false, true, true, false, true, true, false, true] Y, .E⟩ =
      some ⟨app [true, true, true, true, false, false, true, true, true, false, false] X, Y, .E⟩ := rfl

/-- What a halt at the scar would need: E reading `0 0` right before the scar's `0 1`, i.e. two blank cells above
    the scar.  Here B (after E0 A0) reads 0 and C then reads 1 and halts. -/
theorem scar_halt_needs_two_zeros (X Y : Tape) :
    steps 3 ⟨X, app [false, false, false, true] Y, .E⟩ =
      some ⟨app [true, true, true] X, app [true] Y, .C⟩ ∧
    step ⟨app [true, true, true] X, app [true] Y, .C⟩ = none := ⟨rfl, rfl⟩

end H50436
