import Blocks
import TM.PairRun

/-!
# No halt in the first 10^12103 steps, by Lean's kernel alone

`kr` is `next` of `Macro.lean`, on `(p, 3, 0)`, written for
a long run in the kernel (`TM/PairRun.lean`), and here 131,072 rounds are run.  `BlocksLong.lean` goes much further with
compiled code (`native_decide`).
-/

set_option Elab.async false

namespace H151747.LongKernel

open TM TM.KRun

abbrev kr : Bool × Nat × Nat → Option (Bool × Nat × Nat) := PairRun.round 2 3 4 6

/-- The state of the kernel run as a state of the map. -/
def toK (s : Bool × Nat × Nat) : K × Nat × Nat := (if s.1 then .q else .p, s.2.1, s.2.2)

theorem kr_next {s t : Bool × Nat × Nat} (h : kr s = some t) : next (toK s) = some (toK t) := by
  obtain ⟨j, u, v⟩ := s
  rw [show toK (j, u, v) = (if j then .q else .p, u, v) from rfl]
  simp only [next]
  rcases PairRun.round_cases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
  · rw [ite_eq_right (show ¬(u = v ∨ u = v + 1) by omega), ite_eq_left h1]
    cases j <;> rfl
  · rw [ite_eq_right (show ¬(u = v ∨ u = v + 1) by omega), ite_eq_right (show ¬u < v by omega)]
    cases j <;> rfl

theorem orbit_of {n : Nat} {t : Bool × Nat × Nat} (h : iter kr n (false, 3, 0) = some t) : orbit n = some (toK t) := by
  have := KRun.iter_orbit (o := orbit) (g := toK) (fun k r t ho hr => by simp only [orbit, ho, Option.bind, kr_next hr])
    n 0 _ t rfl h
  rwa [Nat.zero_add] at this

theorem long_of {N u m : Nat} {c : Config} (h : Nat.ble N (2 * u) = true) (hm : 2 * u ≤ m)
    (hc : steps m init = some c) : ∃ c, steps N init = some c := by
  have := Nat.ble_eq.mp h
  exact TM.steps_le trans (show steps (N + (m - N)) init = some c by rw [show N + (m - N) = m by omega]; exact hc)

def s0 : Bool × Nat × Nat := (false, 3, 0)
def s1 : Bool × Nat × Nat := after% KRun.dbl kr 12 s0
def s2 : Bool × Nat × Nat := after% KRun.dbl kr 12 s1
def s3 : Bool × Nat × Nat := after% KRun.dbl kr 12 s2
def s4 : Bool × Nat × Nat := after% KRun.dbl kr 12 s3
def s5 : Bool × Nat × Nat := after% KRun.dbl kr 12 s4
def s6 : Bool × Nat × Nat := after% KRun.dbl kr 12 s5
def s7 : Bool × Nat × Nat := after% KRun.dbl kr 12 s6
def s8 : Bool × Nat × Nat := after% KRun.dbl kr 12 s7
def s9 : Bool × Nat × Nat := after% KRun.dbl kr 12 s8
def s10 : Bool × Nat × Nat := after% KRun.dbl kr 12 s9
def s11 : Bool × Nat × Nat := after% KRun.dbl kr 12 s10
def s12 : Bool × Nat × Nat := after% KRun.dbl kr 12 s11
def s13 : Bool × Nat × Nat := after% KRun.dbl kr 12 s12
def s14 : Bool × Nat × Nat := after% KRun.dbl kr 12 s13
def s15 : Bool × Nat × Nat := after% KRun.dbl kr 12 s14
def s16 : Bool × Nat × Nat := after% KRun.dbl kr 12 s15
def s17 : Bool × Nat × Nat := after% KRun.dbl kr 12 s16
def s18 : Bool × Nat × Nat := after% KRun.dbl kr 12 s17
def s19 : Bool × Nat × Nat := after% KRun.dbl kr 12 s18
def s20 : Bool × Nat × Nat := after% KRun.dbl kr 12 s19
def s21 : Bool × Nat × Nat := after% KRun.dbl kr 12 s20
def s22 : Bool × Nat × Nat := after% KRun.dbl kr 12 s21
def s23 : Bool × Nat × Nat := after% KRun.dbl kr 12 s22
def s24 : Bool × Nat × Nat := after% KRun.dbl kr 12 s23
def s25 : Bool × Nat × Nat := after% KRun.dbl kr 12 s24
def s26 : Bool × Nat × Nat := after% KRun.dbl kr 12 s25
def s27 : Bool × Nat × Nat := after% KRun.dbl kr 12 s26
def s28 : Bool × Nat × Nat := after% KRun.dbl kr 12 s27
def s29 : Bool × Nat × Nat := after% KRun.dbl kr 12 s28
def s30 : Bool × Nat × Nat := after% KRun.dbl kr 12 s29
def s31 : Bool × Nat × Nat := after% KRun.dbl kr 12 s30
def s32 : Bool × Nat × Nat := after% KRun.dbl kr 12 s31

theorem h1 : iter kr 4096 s0 = some s1 := stage (it := iter kr) (n := 0) (j := 12) iter_one iter_add rfl (by decide +kernel) rfl
theorem h2 : iter kr 8192 s0 = some s2 := stage (it := iter kr) (n := 4096) (j := 12) iter_one iter_add h1 (by decide +kernel) rfl
theorem h3 : iter kr 12288 s0 = some s3 := stage (it := iter kr) (n := 8192) (j := 12) iter_one iter_add h2 (by decide +kernel) rfl
theorem h4 : iter kr 16384 s0 = some s4 := stage (it := iter kr) (n := 12288) (j := 12) iter_one iter_add h3 (by decide +kernel) rfl
theorem h5 : iter kr 20480 s0 = some s5 := stage (it := iter kr) (n := 16384) (j := 12) iter_one iter_add h4 (by decide +kernel) rfl
theorem h6 : iter kr 24576 s0 = some s6 := stage (it := iter kr) (n := 20480) (j := 12) iter_one iter_add h5 (by decide +kernel) rfl
theorem h7 : iter kr 28672 s0 = some s7 := stage (it := iter kr) (n := 24576) (j := 12) iter_one iter_add h6 (by decide +kernel) rfl
theorem h8 : iter kr 32768 s0 = some s8 := stage (it := iter kr) (n := 28672) (j := 12) iter_one iter_add h7 (by decide +kernel) rfl
theorem h9 : iter kr 36864 s0 = some s9 := stage (it := iter kr) (n := 32768) (j := 12) iter_one iter_add h8 (by decide +kernel) rfl
theorem h10 : iter kr 40960 s0 = some s10 := stage (it := iter kr) (n := 36864) (j := 12) iter_one iter_add h9 (by decide +kernel) rfl
theorem h11 : iter kr 45056 s0 = some s11 := stage (it := iter kr) (n := 40960) (j := 12) iter_one iter_add h10 (by decide +kernel) rfl
theorem h12 : iter kr 49152 s0 = some s12 := stage (it := iter kr) (n := 45056) (j := 12) iter_one iter_add h11 (by decide +kernel) rfl
theorem h13 : iter kr 53248 s0 = some s13 := stage (it := iter kr) (n := 49152) (j := 12) iter_one iter_add h12 (by decide +kernel) rfl
theorem h14 : iter kr 57344 s0 = some s14 := stage (it := iter kr) (n := 53248) (j := 12) iter_one iter_add h13 (by decide +kernel) rfl
theorem h15 : iter kr 61440 s0 = some s15 := stage (it := iter kr) (n := 57344) (j := 12) iter_one iter_add h14 (by decide +kernel) rfl
theorem h16 : iter kr 65536 s0 = some s16 := stage (it := iter kr) (n := 61440) (j := 12) iter_one iter_add h15 (by decide +kernel) rfl
theorem h17 : iter kr 69632 s0 = some s17 := stage (it := iter kr) (n := 65536) (j := 12) iter_one iter_add h16 (by decide +kernel) rfl
theorem h18 : iter kr 73728 s0 = some s18 := stage (it := iter kr) (n := 69632) (j := 12) iter_one iter_add h17 (by decide +kernel) rfl
theorem h19 : iter kr 77824 s0 = some s19 := stage (it := iter kr) (n := 73728) (j := 12) iter_one iter_add h18 (by decide +kernel) rfl
theorem h20 : iter kr 81920 s0 = some s20 := stage (it := iter kr) (n := 77824) (j := 12) iter_one iter_add h19 (by decide +kernel) rfl
theorem h21 : iter kr 86016 s0 = some s21 := stage (it := iter kr) (n := 81920) (j := 12) iter_one iter_add h20 (by decide +kernel) rfl
theorem h22 : iter kr 90112 s0 = some s22 := stage (it := iter kr) (n := 86016) (j := 12) iter_one iter_add h21 (by decide +kernel) rfl
theorem h23 : iter kr 94208 s0 = some s23 := stage (it := iter kr) (n := 90112) (j := 12) iter_one iter_add h22 (by decide +kernel) rfl
theorem h24 : iter kr 98304 s0 = some s24 := stage (it := iter kr) (n := 94208) (j := 12) iter_one iter_add h23 (by decide +kernel) rfl
theorem h25 : iter kr 102400 s0 = some s25 := stage (it := iter kr) (n := 98304) (j := 12) iter_one iter_add h24 (by decide +kernel) rfl
theorem h26 : iter kr 106496 s0 = some s26 := stage (it := iter kr) (n := 102400) (j := 12) iter_one iter_add h25 (by decide +kernel) rfl
theorem h27 : iter kr 110592 s0 = some s27 := stage (it := iter kr) (n := 106496) (j := 12) iter_one iter_add h26 (by decide +kernel) rfl
theorem h28 : iter kr 114688 s0 = some s28 := stage (it := iter kr) (n := 110592) (j := 12) iter_one iter_add h27 (by decide +kernel) rfl
theorem h29 : iter kr 118784 s0 = some s29 := stage (it := iter kr) (n := 114688) (j := 12) iter_one iter_add h28 (by decide +kernel) rfl
theorem h30 : iter kr 122880 s0 = some s30 := stage (it := iter kr) (n := 118784) (j := 12) iter_one iter_add h29 (by decide +kernel) rfl
theorem h31 : iter kr 126976 s0 = some s31 := stage (it := iter kr) (n := 122880) (j := 12) iter_one iter_add h30 (by decide +kernel) rfl
theorem h32 : iter kr 131072 s0 = some s32 := stage (it := iter kr) (n := 126976) (j := 12) iter_one iter_add h31 (by decide +kernel) rfl

/-- **The first 131,072 rounds do not halt, and neither do the first 10^12103 steps** (kernel). -/
theorem long_run : (∀ i, i ≤ 131072 → orbit i ≠ none) ∧ ∃ c, steps (10 ^ 12103) init = some c := by
  have ho := orbit_of h32
  constructor
  · intro i hi
    refine orbit_before (131072 - i) ?_
    rw [show i + (131072 - i) = 131072 by omega, ho]
    simp
  · obtain ⟨m, c, hm, hc⟩ := orbit_steps ho
    exact long_of (u := s32.2.1) (by decide +kernel) hm hc

end H151747.LongKernel
