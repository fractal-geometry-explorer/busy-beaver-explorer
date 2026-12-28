import Bound

/-!
# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: 101 resets from the blank tape, checked by the kernel

`orbitFrom` (`Orbit.lean`) evaluated by Lean's kernel: from the blank tape the machine reaches the left-end visit
after its 101st reset, a tape whose last 1 lies more than 10^95 cells right of the head.  By `no_halt_of_orbit`
it runs at least 10^95 steps without halting.  The evaluation takes about 90 seconds.  Compiled evaluation
(`native_decide`, which trusts the compiler too) goes on to the 2,001st reset: no halt in 10^1966 steps.
-/

namespace H140963

open TM

def orbitOk (N B : Nat) : Bool :=
  match orbitFrom 1000000000000 N with
  | some ks => decide (B ≤ 5 + digsLenRL ks) && ks.any (fun (_, n) => decide (0 < n))
  | none => false

theorem ex_ne_nil : ∀ ks : List (Nat × Nat), ks.any (fun (_, n) => decide (0 < n)) = true → ex ks ≠ []
  | [], h => by simp at h
  | (v, n) :: ks, h => by
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h
    intro he
    simp only [ex, List.append_eq_nil_iff, List.replicate_eq_nil_iff] at he
    rcases h with h | h
    · omega
    · exact ex_ne_nil ks h he.2

theorem no_halt_of_ok (N B : Nat) (h : orbitOk N B = true) : ∃ c, steps B init = some c := by
  unfold orbitOk at h
  split at h
  · rename_i ks hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c, hc⟩ := no_halt_of_orbit _ N ks hk (ex_ne_nil ks h.2)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h.1
    rw [hd] at hc
    exact steps_le trans hc
  · cases h

set_option exponentiation.threshold 2000 in
/-- **No halt in the first 10^1966 steps** (compiled evaluation, `native_decide`): 2,001 resets, about 4 minutes. The tape
then reaches about 2.88·10^1966 cells right of the head. -/
theorem no_halt_1e1966 : ∃ c, steps (10 ^ 1966) init = some c :=
  no_halt_of_ok 2000 (10 ^ 1966) (by native_decide)

/-- **No halt in the first 10^95 steps** (kernel): the machine gets through 101 resets. -/
theorem no_halt_1e95 : ∃ c, steps (10 ^ 95) init = some c :=
  no_halt_of_ok 100 (10 ^ 95) (by decide +kernel)

end H140963
