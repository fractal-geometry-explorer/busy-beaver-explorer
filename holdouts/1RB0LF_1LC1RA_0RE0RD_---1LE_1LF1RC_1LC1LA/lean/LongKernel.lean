import ClosedMap
import TM.KRun

/-!
# No halt in the first 10^15300 steps, by Lean's kernel alone

`kG` is the closed map `G` of `ClosedMap.lean`, written for a long run in the kernel (`TM/KRun.lean`), and here 65,537
resets from the block `1^44` are run.  `ClosedLong.lean` goes further with compiled code (`native_decide`).
-/

set_option Elab.async false

namespace H165234.LongKernel

open TM TM.KRun

def kstop (e : Nat) : Nat := force (lg e - 2) fun s => bif Nat.ble (e + s + 2) (2 ^ (s + 3)) then s else s + 1

def kG (t : Nat) : Option Nat :=
  bif t % 2 == 0 then force (t / 2) fun h => force (3 * h + 1 + 2 * (h % 2)) some
  else force ((t + 11) / 2) fun e => force (kstop e) fun s => force (e + s) fun P => force (2 ^ (s + 2)) fun B =>
    bif P == B then none
    else bif P + 2 == 2 * B then force (6 * B + s - 5 + 2 * (s % 2)) some
    else force (P + 2 * B - 7 + 2 * (P % 2)) some

theorem kstop_eq (e : Nat) : kstop e = stop e := by
  simp only [kstop, stop, lg_eq, force_eq, cond_eq_ite, Nat.ble_eq]

theorem kG_eq (t : Nat) : kG t = G t := by
  simp only [kG, G, kstop_eq, force_eq, cond_eq_ite, beq_iff_eq]

theorem kG_one (t t' : Nat) (h : kG t = some t') : iterG 1 t = some t' := by
  rw [kG_eq] at h; simp only [iterG, h]

theorem iterG_add : ∀ m n t t', iterG m t = some t' → iterG (m + n) t = iterG n t'
  | 0, n, t, t', h => by cases h; rw [Nat.zero_add]
  | m + 1, n, t, t', h => by
    rw [show m + 1 + n = m + n + 1 by omega]
    simp only [iterG] at h ⊢
    split at h
    · exact iterG_add m n _ _ h
    · cases h

theorem passes_of {n N t : Nat} (h : iterG n 44 = some t)
    (ht : (t % 2 == 0 && Nat.ble N (12 * ((t - 4) / 4 * ((t - 4) / 4)))) = true) : passes n N = true := by
  unfold passes
  rw [h]
  simpa only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] using ht

def s0 : Nat := 44
def s1 : Nat := after% dbl kG 13 s0
def s2 : Nat := after% dbl kG 13 s1
def s3 : Nat := after% dbl kG 13 s2
def s4 : Nat := after% dbl kG 13 s3
def s5 : Nat := after% dbl kG 13 s4
def s6 : Nat := after% dbl kG 13 s5
def s7 : Nat := after% dbl kG 13 s6
def s8 : Nat := after% dbl kG 13 s7
def s9 : Nat := after% dbl kG 0 s8

theorem h1 : iterG 8192 s0 = some s1 := stage (n := 0) (j := 13) kG_one iterG_add rfl (by decide +kernel) rfl
theorem h2 : iterG 16384 s0 = some s2 := stage (n := 8192) (j := 13) kG_one iterG_add h1 (by decide +kernel) rfl
theorem h3 : iterG 24576 s0 = some s3 := stage (n := 16384) (j := 13) kG_one iterG_add h2 (by decide +kernel) rfl
theorem h4 : iterG 32768 s0 = some s4 := stage (n := 24576) (j := 13) kG_one iterG_add h3 (by decide +kernel) rfl
theorem h5 : iterG 40960 s0 = some s5 := stage (n := 32768) (j := 13) kG_one iterG_add h4 (by decide +kernel) rfl
theorem h6 : iterG 49152 s0 = some s6 := stage (n := 40960) (j := 13) kG_one iterG_add h5 (by decide +kernel) rfl
theorem h7 : iterG 57344 s0 = some s7 := stage (n := 49152) (j := 13) kG_one iterG_add h6 (by decide +kernel) rfl
theorem h8 : iterG 65536 s0 = some s8 := stage (n := 57344) (j := 13) kG_one iterG_add h7 (by decide +kernel) rfl
theorem h9 : iterG 65537 s0 = some s9 := stage (n := 65536) (j := 0) kG_one iterG_add h8 (by decide +kernel) rfl

/-- **The first 65,537 resets do not halt, and the machine does not halt in its first 10^15300 steps** (kernel). -/
theorem long_run : (∃ t, iterG 65537 44 = some t) ∧ ∃ c, steps (10 ^ 15300) init = some c :=
  no_halt_of_run (passes_of h9 (by decide +kernel))

end H165234.LongKernel
