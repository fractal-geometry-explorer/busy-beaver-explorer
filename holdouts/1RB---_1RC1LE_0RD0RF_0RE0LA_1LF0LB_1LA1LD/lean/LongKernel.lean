import Leap
import TM.KRun

/-!
# No halt in the first 10^5659 steps, by Lean's kernel alone

`kleap` is the map in leaps, `mstep` and `leap` of `MapThm.lean` and `Leap.lean`, written for a long run in the kernel (`TM/KRun.lean`), and here
131,074 leaps from `(7, 1, 0)` are run.  `LeapLong.lean` goes further with compiled code (`native_decide`).
-/

set_option Elab.async false

namespace H26350.LongKernel

open TM TM.KRun

/-- The triple with its counts as numerals. -/
def emit (x m : Nat) (s : Bool) : Option (Nat × Nat × Bool) :=
  force x fun x => force m fun m => bif s then some (x, m, true) else some (x, m, false)

theorem emit_eq (x m : Nat) (s : Bool) : emit x m s = some (x, m, s) := by cases s <;> simp only [emit, force_eq] <;> rfl

def kmstep (x m : Nat) (s : Bool) : Option (Nat × Nat × Bool) :=
  bif m % 2 == 0 then
    bif Nat.ble 1 x then emit (x - 1) (m + 4) (!s) else emit ((m + 6) / 2) (bif s then 3 else 1) false
  else bif x == 0 then none
  else force ((m + 5) / 2) fun h =>
    bif Nat.ble h x then emit (x - h) (2 * m + 7 - bif s then 1 else 0) s
    else bif x + 1 == h && s == false then emit (2 * x + 3) 1 false
    else emit (2 * x + 1) (m + 4 - 2 * x) (!s)

theorem kmstep_eq (x m : Nat) (s : Bool) : kmstep x m s = mstep x m s := by
  simp only [kmstep, mstep, emit_eq, force_eq, cond_eq_ite, beq_iff_eq, Nat.ble_eq, Bool.and_eq_true]

/-- `leap`. -/
def kleap : Nat × Nat × Bool → Option (Nat × Nat × Bool)
  | (x, m, s) =>
    bif m % 2 == 0 && Nat.ble 1 x then emit 0 (m + 4 * x) (bif x % 2 == 0 then s else !s)
    else bif m % 2 == 1 && (Nat.ble m 3 && (s == false && Nat.ble 64 x)) then
      force (m / 2 + 4) fun a => force (lg (x + a) - lg a - 1) fun j => force (a * 2 ^ j) fun b =>
        emit (x + j + a - b) (2 * (b - 4) + 1) false
    else kmstep x m s

theorem kleap_eq (p : Nat × Nat × Bool) : kleap p = leap p := by
  obtain ⟨x, m, s⟩ := p
  simp only [kleap, leap, safe, kmstep_eq, emit_eq, force_eq, lg_eq, cond_eq_ite, beq_iff_eq, Nat.ble_eq, Bool.and_eq_true,
    Nat.shiftLeft_eq]

theorem kleap_one (s t : Nat × Nat × Bool) (h : kleap s = some t) : leaps 1 s = some t := by
  rw [kleap_eq] at h; simp only [leaps, h]

theorem leaps_add : ∀ (m n : Nat) (s t : Nat × Nat × Bool), leaps m s = some t → leaps (m + n) s = leaps n t
  | 0, n, s, t, h => by cases h; rw [Nat.zero_add]
  | m + 1, n, s, t, h => by
    rw [show m + 1 + n = m + n + 1 by omega]
    simp only [leaps] at h ⊢
    split at h
    · exact leaps_add m n _ _ h
    · cases h

theorem passes_of {N T x m : Nat} {s : Bool} (h : leaps N (7, 1, false) = some (x, m, s))
    (hm : (m % 2 == 0) = true) (hT : Nat.ble (T + 2 * x) (6 * (x * x)) = true) : passes N T = true := by
  unfold passes
  rw [h]
  simp only [hm, Bool.true_and, decide_eq_true_eq]
  exact Nat.ble_eq.mp hT

def s0 : Nat × Nat × Bool := (7, 1, false)
def s1 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s0
def s2 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s1
def s3 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s2
def s4 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s3
def s5 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s4
def s6 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s5
def s7 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s6
def s8 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s7
def s9 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s8
def s10 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s9
def s11 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s10
def s12 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s11
def s13 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s12
def s14 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s13
def s15 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s14
def s16 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s15
def s17 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s16
def s18 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s17
def s19 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s18
def s20 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s19
def s21 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s20
def s22 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s21
def s23 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s22
def s24 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s23
def s25 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s24
def s26 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s25
def s27 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s26
def s28 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s27
def s29 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s28
def s30 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s29
def s31 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s30
def s32 : Nat × Nat × Bool := after% KRun.dbl kleap 12 s31
def s33 : Nat × Nat × Bool := after% KRun.dbl kleap 1 s32

theorem h1 : leaps 4096 s0 = some s1 := stage (n := 0) (j := 12) kleap_one leaps_add rfl (by decide +kernel) rfl
theorem h2 : leaps 8192 s0 = some s2 := stage (n := 4096) (j := 12) kleap_one leaps_add h1 (by decide +kernel) rfl
theorem h3 : leaps 12288 s0 = some s3 := stage (n := 8192) (j := 12) kleap_one leaps_add h2 (by decide +kernel) rfl
theorem h4 : leaps 16384 s0 = some s4 := stage (n := 12288) (j := 12) kleap_one leaps_add h3 (by decide +kernel) rfl
theorem h5 : leaps 20480 s0 = some s5 := stage (n := 16384) (j := 12) kleap_one leaps_add h4 (by decide +kernel) rfl
theorem h6 : leaps 24576 s0 = some s6 := stage (n := 20480) (j := 12) kleap_one leaps_add h5 (by decide +kernel) rfl
theorem h7 : leaps 28672 s0 = some s7 := stage (n := 24576) (j := 12) kleap_one leaps_add h6 (by decide +kernel) rfl
theorem h8 : leaps 32768 s0 = some s8 := stage (n := 28672) (j := 12) kleap_one leaps_add h7 (by decide +kernel) rfl
theorem h9 : leaps 36864 s0 = some s9 := stage (n := 32768) (j := 12) kleap_one leaps_add h8 (by decide +kernel) rfl
theorem h10 : leaps 40960 s0 = some s10 := stage (n := 36864) (j := 12) kleap_one leaps_add h9 (by decide +kernel) rfl
theorem h11 : leaps 45056 s0 = some s11 := stage (n := 40960) (j := 12) kleap_one leaps_add h10 (by decide +kernel) rfl
theorem h12 : leaps 49152 s0 = some s12 := stage (n := 45056) (j := 12) kleap_one leaps_add h11 (by decide +kernel) rfl
theorem h13 : leaps 53248 s0 = some s13 := stage (n := 49152) (j := 12) kleap_one leaps_add h12 (by decide +kernel) rfl
theorem h14 : leaps 57344 s0 = some s14 := stage (n := 53248) (j := 12) kleap_one leaps_add h13 (by decide +kernel) rfl
theorem h15 : leaps 61440 s0 = some s15 := stage (n := 57344) (j := 12) kleap_one leaps_add h14 (by decide +kernel) rfl
theorem h16 : leaps 65536 s0 = some s16 := stage (n := 61440) (j := 12) kleap_one leaps_add h15 (by decide +kernel) rfl
theorem h17 : leaps 69632 s0 = some s17 := stage (n := 65536) (j := 12) kleap_one leaps_add h16 (by decide +kernel) rfl
theorem h18 : leaps 73728 s0 = some s18 := stage (n := 69632) (j := 12) kleap_one leaps_add h17 (by decide +kernel) rfl
theorem h19 : leaps 77824 s0 = some s19 := stage (n := 73728) (j := 12) kleap_one leaps_add h18 (by decide +kernel) rfl
theorem h20 : leaps 81920 s0 = some s20 := stage (n := 77824) (j := 12) kleap_one leaps_add h19 (by decide +kernel) rfl
theorem h21 : leaps 86016 s0 = some s21 := stage (n := 81920) (j := 12) kleap_one leaps_add h20 (by decide +kernel) rfl
theorem h22 : leaps 90112 s0 = some s22 := stage (n := 86016) (j := 12) kleap_one leaps_add h21 (by decide +kernel) rfl
theorem h23 : leaps 94208 s0 = some s23 := stage (n := 90112) (j := 12) kleap_one leaps_add h22 (by decide +kernel) rfl
theorem h24 : leaps 98304 s0 = some s24 := stage (n := 94208) (j := 12) kleap_one leaps_add h23 (by decide +kernel) rfl
theorem h25 : leaps 102400 s0 = some s25 := stage (n := 98304) (j := 12) kleap_one leaps_add h24 (by decide +kernel) rfl
theorem h26 : leaps 106496 s0 = some s26 := stage (n := 102400) (j := 12) kleap_one leaps_add h25 (by decide +kernel) rfl
theorem h27 : leaps 110592 s0 = some s27 := stage (n := 106496) (j := 12) kleap_one leaps_add h26 (by decide +kernel) rfl
theorem h28 : leaps 114688 s0 = some s28 := stage (n := 110592) (j := 12) kleap_one leaps_add h27 (by decide +kernel) rfl
theorem h29 : leaps 118784 s0 = some s29 := stage (n := 114688) (j := 12) kleap_one leaps_add h28 (by decide +kernel) rfl
theorem h30 : leaps 122880 s0 = some s30 := stage (n := 118784) (j := 12) kleap_one leaps_add h29 (by decide +kernel) rfl
theorem h31 : leaps 126976 s0 = some s31 := stage (n := 122880) (j := 12) kleap_one leaps_add h30 (by decide +kernel) rfl
theorem h32 : leaps 131072 s0 = some s32 := stage (n := 126976) (j := 12) kleap_one leaps_add h31 (by decide +kernel) rfl
theorem h33 : leaps 131074 s0 = some s33 := stage (n := 131072) (j := 1) kleap_one leaps_add h32 (by decide +kernel) rfl

/-- **The first 131,074 leaps do not halt, and the machine does not halt in its first 10^5659 steps** (kernel). -/
theorem long_run : (∃ p, leaps 131074 (7, 1, false) = some p) ∧ ∃ c, steps (10 ^ 5659) init = some c :=
  no_halt_of_leaps (passes_of h33 (by decide +kernel) (by decide +kernel))

end H26350.LongKernel
