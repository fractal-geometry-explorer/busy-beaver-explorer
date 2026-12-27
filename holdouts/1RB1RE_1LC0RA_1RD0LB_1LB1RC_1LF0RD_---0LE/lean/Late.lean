import Closed
import Phase1
import TM.PowSieve

/-!
# 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE: a halt would come late

The machine halts exactly when its orbit, from 1 under `n -> 3n + 3k + 14 - 10·2^k`, lands on a threshold
`h t = 5·2^t - t - 6`.  `TM.PowSieve` walks back from each threshold by remainders and finds that no orbit from a small
start can land on `h t` for `t` in a long range.  So a halt needs a larger `t`, and a tape with more than `2^t` cells.

* `halt_late`: if the thresholds up to level `T` are clear, a halt comes after a tape with more than `4·2^T` cells;
* `runs_past`: then the machine runs for `2^T` steps without halting;
* `no_halt_20000`: so there is no halt in the first `2^20000` steps (more than 10^6020), checked by the kernel.
  `Long.lean` has `T = 10^10`, with compiled code.
-/

namespace H87254

open TM TM.PowSieve

theorem orb_step (i n k : Nat) (h : orbit i = some n) (hn : 0 < n) (h₁ : 5 * 2 ^ k < n + k + 6) (h₂ : n + k + 7 < 10 * 2 ^ k) :
    orbit (i + 1) = some (3 * n + 3 * k + 14 - 10 * 2 ^ k) := by
  have hc := next_closed k n (by unfold H87254.h; omega) (by unfold H87254.h; rw [(pow_facts k).2]; omega)
  rw [show orbit (i + 1) = (orbit i).bind next from rfl, h]; exact hc

theorem rep_pair (a b : Bool) (S : Tape) : ∀ n i, rep n [a, b] S (2 * n + i) = S i
  | 0, i => by rw [show 2 * 0 + i = i by omega]; rfl
  | n + 1, i => by
    rw [show 2 * (n + 1) + i = 2 * n + i + 1 + 1 by omega]; exact rep_pair a b S n i

/-- **A halt comes late**: it needs a landing on a threshold `h t` with `T ≤ t`, so a tape with more than `4·2^T`
cells before it. -/
theorem halt_late {T : Nat} (hT : T ≤ 10 ^ 16) (h10 : 10 ≤ T) (hc : Clear 600 T) (hh : HaltsFromBlank) :
    ∃ m c n, steps m init = some c ∧ 4 * 2 ^ T < n ∧ n ≤ m := by
  obtain ⟨j, hj⟩ := halts_iff_orbit.1 hh
  obtain ⟨i, t, y, ht, hit, hy⟩ := landing (orb := orbit) (a := 1) (k := 0) (f := 3000) (j := j) rfl orb_step (by decide)
    (by decide) (by decide) (by decide +kernel) hT hc hj
  have hb := hit.big (by omega)
  have hp : 2 ^ T ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  obtain ⟨-, m, -, hs⟩ := orbit_reach i y hy
  have h1 : (S y).r (2 * y + 0 + 1) = true := by
    show rep y [true, false] (cons true blank) (2 * y + 0) = true
    rw [rep_pair]; rfl
  exact ⟨m, _, y, hs, by omega, by have := time_ge hs (.inr h1); omega⟩

theorem runs_past {T : Nat} (hT : T ≤ 10 ^ 16) (h10 : 10 ≤ T) (hc : Clear 600 T) :
    ∀ s, s ≤ 2 ^ T → ∃ c, steps s init = some c :=
  runs_to fun hh => by
    obtain ⟨m, c, n, hm, hn, hw⟩ := halt_late hT h10 hc hh
    exact ⟨m, c, by omega, hm⟩

/-- **No halt in the first `2^20000` steps**, checked by the kernel. -/
theorem no_halt_20000 : ∀ s, s ≤ 2 ^ 20000 → ∃ c, steps s init = some c :=
  runs_past (T := 20000) (by omega) (by omega) clear_20000

end H87254
