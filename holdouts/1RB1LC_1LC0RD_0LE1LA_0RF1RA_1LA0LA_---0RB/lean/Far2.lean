import Far

/-!
# 1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB: the event orbit, evaluated further

The same argument as `no_halt_native` in `Far.lean` (`long_run`), with 30,000,000 events: after them the anchor's
block right of the head has more than 10^132533 ones (2^440265 ≤ c, found with `c/evmap.c -n 30000000`), so the
machine does not halt in its first 10^132533 steps.  Compiled evaluation (`native_decide`).
-/

set_option exponentiation.threshold 200000

namespace H134427

/-- The machine does not halt in its first 10^132533 steps (compiled evaluation: 30,000,000 events). -/
theorem no_halt_native_far : ∀ n ≤ 10 ^ 132533, ∃ c, steps n init = some c :=
  long_run 30000000 (10 ^ 132533) (by native_decide)

end H134427
