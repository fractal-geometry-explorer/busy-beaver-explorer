import Jumps

/-!
# 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB: no halt in 10^33 steps

`Era.lean` proves that the present era is the 540-bit counter `iter` fed one F per tick. Here the counter is
run far ahead by whole periods of its low bits.

* **Periods of the low bits.** Split the counter into its lowest `k` bits and the rest (`iter_split`). The low
  bits get one F per tick and nothing else, so they run by themselves; what leaves their top is a stream of
  signals for the rest. Started at 0 they come back to 0 after `2^m` ticks, having sent out one stream `u`
  (`per_sound`, for every `k`). `per` finds `m` and `u` from those of `k - 1`: the new bit reads `u` once, and
  if `u` has an odd number of F's (a bit changes only on an F) it reads it twice (`par_feed`).
* **Jumps.** So `J` periods of the low 89 bits, `J · 2^48` ticks, send `J` copies of `u` into the upper 451
  bits, and a compiled run (`native_decide`) checks that no signal leaves the top of the counter (`jumps_ok`).
* **Steps.** A tick from the turnaround with `6n + 1` ones takes at least `6n` steps (the head runs back over
  the block, `tick_ge`), so `K` ticks take at least `3K^2 + 3K` steps (`tb_eq`).

With `J = 100`: the machine does not halt in the first `1,081,420 + 3K^2 + 3K` steps, `K = 100 · 2^48`, which
is more than `2·10^33` (`no_halt_1e33`).
-/

namespace H6741

open TM

theorem per89_m : (per 89).1 = 48 := by native_decide

/-- 100 periods of the low 89 bits leave nothing out of the top (compiled run, about 5.8 · 10^8 signals). -/
theorem jumps_ok : (feedJ 100 hi0 (per 89).2).isSome = true := by native_decide

/-- The counter does not overflow in the first `100 · 2^48` ticks of the era. -/
theorem iter_far : ∃ ws, iter (100 * 2 ^ 48) era0 = some ws := by
  rw [era0_split, iter_split, ← per89_m, lowrun_rep (per_sound 89) 100, feed_rep]
  cases h : feedJ 100 hi0 (per 89).2 with
  | none => have hj := jumps_ok; rw [h] at hj; cases hj
  | some w => exact ⟨_, rfl⟩

/-- **No halt in the first `1,081,420 + 3K^2 + 3K` steps**, `K = 100 · 2^48`. -/
theorem no_halt_far : ∃ c, steps (1081420 + tb 1 (100 * 2 ^ 48)) init = some c := by
  obtain ⟨ws, h⟩ := iter_far
  obtain ⟨n, hn, hs⟩ := era_start_ge.trans (era_reach_ge _ 1 era0 ws h)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact steps_le trans hs

/-- **No halt in the first 2 · 10^33 steps** from blank tape. -/
theorem no_halt_1e33 : ∃ c, steps (2 * 10 ^ 33) init = some c := by
  obtain ⟨c, h⟩ := no_halt_far
  have e := tb_eq (100 * 2 ^ 48) 1
  have hle : 2 * 10 ^ 33 ≤ 1081420 + tb 1 (100 * 2 ^ 48) := by
    have : 2 * 10 ^ 33 + 3 * (100 * 2 ^ 48) ≤ 1081420 + 6 * 1 * (100 * 2 ^ 48) + 3 * (100 * 2 ^ 48) * (100 * 2 ^ 48) := by
      exact Nat.le_of_ble_eq_true rfl
    omega
  obtain ⟨e', he⟩ := Nat.exists_eq_add_of_le hle
  rw [he] at h
  exact steps_le trans h

end H6741
