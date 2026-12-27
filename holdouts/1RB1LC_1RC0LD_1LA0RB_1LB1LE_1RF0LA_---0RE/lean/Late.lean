import Closed
import Orbit
import TM.PowSieve

/-!
# 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE: a halt would come late

The machine halts exactly when its orbit, from 10 (with `N = 2n + 2` ones on the tape) under `n -> 3n + 3k + 14 - 10·2^k`, lands on a threshold
`h t = 5·2^t - t - 6`.  `TM.PowSieve` walks back from each threshold by remainders and finds that no orbit from a small
start can land on `h t` for `t` in a long range.  So a halt needs a larger `t`, and a tape with more than `2^t` cells.

* `halt_late`: if the thresholds up to level `T` are clear, a halt comes after a tape with more than `4·2^T` cells;
* `runs_past`: then the machine runs for `2^T` steps without halting;
* `no_halt_20000`: so there is no halt in the first `2^20000` steps (more than 10^6020), checked by the kernel.
  `Long.lean` has `T = 10^10`, with compiled code.
-/

namespace H167198

open TM TM.PowSieve

/-- `n` after `i` rounds, where the tape has `2n + 2` ones. -/
def orb (i : Nat) : Option Nat := (orbit i).map (fun N => N / 2 - 1)

theorem orbit_of_orb {i n : Nat} (h : orb i = some n) (hn : 0 < n) : orbit i = some (2 * n + 2) := by
  unfold orb at h
  cases e : orbit i with
  | none => rw [e] at h; cases h
  | some N =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have := (orbit_reach i N e).1
    congr 1; omega

theorem orb_step (i n k : Nat) (h : orb i = some n) (hn : 0 < n) (h₁ : 5 * 2 ^ k < n + k + 6) (h₂ : n + k + 7 < 10 * 2 ^ k) :
    orb (i + 1) = some (3 * n + 3 * k + 14 - 10 * 2 ^ k) := by
  have hc := next_closed k n (by unfold H167198.h; omega) (by unfold H167198.h; rw [(pow_facts k).2]; omega)
  unfold orb
  rw [show orbit (i + 1) = (orbit i).bind next from rfl, orbit_of_orb h hn]
  show (next (2 * n + 2)).map _ = _
  rw [hc]
  simp only [Option.map_some, Option.some.injEq]; omega

theorem rep_pair (a b : Bool) (S : Tape) : ∀ n i, rep n [a, b] S (2 * n + i) = S i
  | 0, i => by rw [show 2 * 0 + i = i by omega]; rfl
  | n + 1, i => by
    rw [show 2 * (n + 1) + i = 2 * n + i + 1 + 1 by omega]; exact rep_pair a b S n i

/-- **A halt comes late**: it needs a landing on a threshold `h t` with `T ≤ t`, so a tape with more than `4·2^T`
cells before it. -/
theorem halt_late {T : Nat} (hT : T ≤ 10 ^ 16) (h10 : 10 ≤ T) (hc : Clear 600 T) (hh : HaltsFromBlank) :
    ∃ m c n, steps m init = some c ∧ 4 * 2 ^ T < n ∧ n ≤ m := by
  obtain ⟨j, hj⟩ := halts_iff.1 hh
  obtain ⟨i, t, y, ht, hit, hy⟩ := landing (orb := orb) (a := 10) (k := 1) (f := 3000) (j := j) rfl orb_step (by decide)
    (by decide) (by decide) (by decide +kernel) hT hc (by unfold orb; rw [hj]; rfl)
  have hb := hit.big (by omega)
  have hp : 2 ^ T ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  obtain ⟨-, m, -, hs⟩ := orbit_reach i _ (orbit_of_orb hy (by omega))
  have h1 : (X 1 (2 * y + 2)).r (2 * 1 + 2 * y) = true := by
    show rep 1 [true, false] (rep (2 * y + 2) [true] blank) (2 * 1 + 2 * y) = true
    rw [rep_pair, show rep (2 * y + 2) [true] blank = rep (y + 1) [true, true] blank from (ones2 (y + 1) blank).symm]
    rw [← rep_app_comm, show 2 * y = 2 * y + 0 by omega, rep_pair]; rfl
  exact ⟨m, _, y, hs, by omega, by have := time_ge hs (.inr h1); omega⟩

theorem runs_past {T : Nat} (hT : T ≤ 10 ^ 16) (h10 : 10 ≤ T) (hc : Clear 600 T) :
    ∀ s, s ≤ 2 ^ T → ∃ c, steps s init = some c :=
  runs_to fun hh => by
    obtain ⟨m, c, n, hm, hn, hw⟩ := halt_late hT h10 hc hh
    exact ⟨m, c, by omega, hm⟩

/-- **No halt in the first `2^20000` steps**, checked by the kernel. -/
theorem no_halt_20000 : ∀ s, s ≤ 2 ^ 20000 → ∃ c, steps s init = some c :=
  runs_past (T := 20000) (by omega) (by omega) clear_20000

end H167198
