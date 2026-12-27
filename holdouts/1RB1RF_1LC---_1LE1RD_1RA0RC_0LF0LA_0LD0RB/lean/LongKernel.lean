import Leap
import TM.KRun

/-!
# No halt in the first 10^5082 steps, by Lean's kernel alone

`kleap` is the map in leaps, `emap` and `leap` of `Map.lean` and `Leap.lean`, written for a long run in the kernel (`TM/KRun.lean`), and here
131,074 leaps from `(D, 3, 0)` are run.  `LeapLong.lean` goes further with compiled code (`native_decide`).
-/

set_option Elab.async false

namespace H132148.LongKernel

open TM TM.KRun

deriving instance Inhabited, Lean.ToExpr for Sd

/-- The triple with its counts as numerals. -/
def emit (s : Sd) (n k : Nat) : Option (Sd × Nat × Nat) :=
  force n fun n => force k fun k => match s with
    | .A => some (.A, n, k)
    | .D => some (.D, n, k)

theorem emit_eq (s : Sd) (n k : Nat) : emit s n k = some (s, n, k) := by cases s <;> simp only [emit, force_eq]

def isD : Sd → Bool
  | .A => false
  | .D => true

theorem isD_eq (s : Sd) : isD s = true ↔ s = .D := by cases s <;> simp [isD]

def kemap (s : Sd) (n k : Nat) : Option (Sd × Nat × Nat) :=
  bif k == 0 then bif n % 2 == 0 then emit (oth s) (n + 3) 0 else emit .D (cc s) ((n + 1) / 2)
  else bif n % 2 == 0 then bif k == 1 then emit (oth s) (n + 7) 0 else emit (oth s) (n + 4) (k - 1)
  else bif k == 1 then none
  else bif Nat.ble (n + 5 + 1) (2 * k) then emit s (2 * n + dc s) (k - (n + 5) / 2)
  else bif 2 * k == n + 5 then emit s (2 * n + dc s + 3) 0
  else emit (oth s) (n + 6 - 2 * k) (2 * k)

theorem kemap_eq (s : Sd) (n k : Nat) : kemap s n k = emap (s, n, k) := by
  simp only [kemap, emap, emit_eq, cond_eq_ite, beq_iff_eq, Nat.ble_eq, gt_iff_lt, Nat.lt_iff_add_one_le]

/-- `leap`. -/
def kleap : Sd × Nat × Nat → Option (Sd × Nat × Nat)
  | (s, n, k) =>
    bif n % 2 == 0 then
      bif Nat.ble 2 k then emit (bif (k - 1) % 2 == 0 then s else oth s) (n + 4 * (k - 1)) 1 else kemap s n k
    else bif Nat.ble n 3 && (isD s && Nat.ble 64 k) then
      force ((n + 7) / 2) fun h => force (lg (k + h) - lg h - 1) fun i => force (h * 2 ^ i) fun b =>
        emit .D (2 * b - 7) (k + h + i - b)
    else kemap s n k

theorem kleap_eq (p : Sd × Nat × Nat) : kleap p = leap p := by
  obtain ⟨s, n, k⟩ := p
  simp only [kleap, leap, safe, othn, kemap_eq, emit_eq, force_eq, lg_eq, cond_eq_ite, beq_iff_eq, Nat.ble_eq,
    Bool.and_eq_true, isD_eq, Nat.shiftLeft_eq]

theorem kleap_one (s t : Sd × Nat × Nat) (h : kleap s = some t) : leaps 1 s = some t := by
  rw [kleap_eq] at h; simp only [leaps, h]

theorem leaps_add : ∀ (m n : Nat) (s t : Sd × Nat × Nat), leaps m s = some t → leaps (m + n) s = leaps n t
  | 0, n, s, t, h => by cases h; rw [Nat.zero_add]
  | m + 1, n, s, t, h => by
    rw [show m + 1 + n = m + n + 1 by omega]
    simp only [leaps] at h ⊢
    split at h
    · exact leaps_add m n _ _ h
    · cases h

theorem passes_of {N T n k : Nat} {s : Sd} (h : leaps N (.D, 3, 0) = some (s, n, k))
    (hn : (n % 2 == 0) = true) (hk : Nat.ble 1 k = true) (hT : Nat.ble T (6 * ((k - 1) * (k - 1))) = true) :
    passes N T = true := by
  unfold passes
  rw [h]
  simp only [hn, hk, Bool.true_and, decide_eq_true_eq]
  exact Nat.ble_eq.mp hT

def s0 : Sd × Nat × Nat := (.D, 3, 0)
def s1 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s0
def s2 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s1
def s3 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s2
def s4 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s3
def s5 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s4
def s6 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s5
def s7 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s6
def s8 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s7
def s9 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s8
def s10 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s9
def s11 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s10
def s12 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s11
def s13 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s12
def s14 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s13
def s15 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s14
def s16 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s15
def s17 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s16
def s18 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s17
def s19 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s18
def s20 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s19
def s21 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s20
def s22 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s21
def s23 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s22
def s24 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s23
def s25 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s24
def s26 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s25
def s27 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s26
def s28 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s27
def s29 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s28
def s30 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s29
def s31 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s30
def s32 : Sd × Nat × Nat := after% KRun.dbl kleap 12 s31
def s33 : Sd × Nat × Nat := after% KRun.dbl kleap 1 s32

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

/-- **The first 131,074 leaps do not halt, and the machine does not halt in its first 10^5082 steps** (kernel). -/
theorem long_run : (∃ x, leaps 131074 (.D, 3, 0) = some x) ∧ ∃ c, steps (10 ^ 5082) init = some c :=
  no_halt_of_leaps (passes_of h33 (by decide +kernel) (by decide +kernel) (by decide +kernel))

end H132148.LongKernel
