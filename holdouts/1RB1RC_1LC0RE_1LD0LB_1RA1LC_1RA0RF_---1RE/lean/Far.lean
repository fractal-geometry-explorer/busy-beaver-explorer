import Period
import Bound

/-!
# No halt in the first 10^27 steps

`toEventFrom` runs up to the event that leaves the reservoir `(01)^1,675,675,144`, `after` then makes 18,416,819,765,248 visits after it, in 134
periods of 2^37 visits each.  The visits after an event cost at least `6 n` steps for a block of `n + 2` pairs, so `V` of
them take at least `3 V (V - 1)` steps.  The two programs are proved sound in `Fast.lean` and `Period.lean`; they are
run compiled (`native_decide`), about two minutes, by `check_far.sh`.
-/

namespace H51709

open TM

/-- The event: 1,675,675,144 pairs of the block become the reservoir. -/
theorem event_run : (toEventFrom 200 [false, true] 5 1000000 100000000000).map (·.1) = some 1675675143 := by native_decide

theorem after_run : after 4 134 1000 = some 18416819765248 := by native_decide

theorem no_halt_power : steps (10 ^ 27) init ≠ none := by
  cases h : toEventFrom 200 [false, true] 5 1000000 100000000000 with
  | none => have := event_run; rw [h] at this; cases this
  | some x =>
    obtain ⟨m, r'⟩ := x
    have hm : m = 1675675143 := by have := event_run; rw [h] at this; exact Option.some.inj this
    obtain ⟨k, hk⟩ := toEventFrom_sound h start
    obtain ⟨X, hX⟩ := after_sound (c := 0) after_run (by omega) (Nat.zero_le k) hk
    exact hX.no_halt (by decide)

end H51709
