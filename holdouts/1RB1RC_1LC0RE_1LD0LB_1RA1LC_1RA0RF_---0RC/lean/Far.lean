import Period
import Bound

/-!
# No halt in the first 10^23 steps

`toEventFrom` runs up to the event that leaves the reservoir `(01)^167,750`, `after` then makes 184,683,593,728 visits after it, in 172
periods of 2^30 visits each.  The visits after an event cost at least `6 n` steps for a block of `n + 2` pairs, so `V` of
them take at least `3 V (V - 1)` steps.  The two programs are proved sound in `Fast.lean` and `Period.lean`; they are
run compiled (`native_decide`), about five minutes, by `check_far.sh`.
-/

namespace H181043

open TM

/-- The event: 167,750 pairs of the block become the reservoir. -/
theorem event_run : (toEventFrom 200 r0 200 1000000 100000000000).map (·.1) = some 167749 := by native_decide

theorem after_run : after 3 172 1000 = some 184683593728 := by native_decide

theorem no_halt_power : steps (10 ^ 23) init ≠ none := by
  cases h : toEventFrom 200 r0 200 1000000 100000000000 with
  | none => have := event_run; rw [h] at this; cases this
  | some x =>
    obtain ⟨m, r'⟩ := x
    have hm : m = 167749 := by have := event_run; rw [h] at this; exact Option.some.inj this
    obtain ⟨k, hk⟩ := toEventFrom_sound h start
    obtain ⟨X, hX⟩ := after_sound (c := 0) after_run (by omega) (Nat.zero_le k) hk
    exact hX.no_halt (by decide)

end H181043
