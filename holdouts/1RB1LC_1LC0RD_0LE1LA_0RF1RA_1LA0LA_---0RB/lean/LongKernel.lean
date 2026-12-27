import Far
import TM.KRun

/-!
# No halt in the first 10^586 steps, by Lean's kernel alone

131,072 events of the proved event map from the first anchor, in 16 parts so that the kernel can drop its memory in between
(`TM/KRun.lean`).  `Far.lean` goes further with compiled code (`native_decide`).
-/

set_option Elab.async false

namespace H134427.LongKernel

open TM TM.KRun

deriving instance Inhabited, Lean.ToExpr for St
deriving instance Inhabited, Lean.ToExpr for RS

abbrev evOrbit' (k : Nat) (s : RS) : Option RS := evOrbit s k

theorem event_one (s t : RS) (h : event s = some t) : evOrbit' 1 s = some t := by simp only [evOrbit', evOrbit, h]

theorem event_add : ∀ (m n : Nat) (s t : RS), evOrbit' m s = some t → evOrbit' (m + n) s = evOrbit' n t
  | 0, n, s, t, h => by cases h; rw [Nat.zero_add]
  | m + 1, n, s, t, h => by
    rw [show m + 1 + n = m + n + 1 by omega]
    simp only [evOrbit', evOrbit] at h ⊢
    split at h
    · cases h
    · exact event_add m n _ _ h

/-- An anchor with at least `B` ones right of the head. -/
def big (B : Nat) : RS → Bool
  | ⟨_, .C, (1, c) :: _⟩ => Nat.ble 1 c && Nat.ble B c
  | _ => false

theorem bigAt_of {K B : Nat} {s : RS} (h : evOrbit' K first = some s) (hB : big B s = true) : bigAt K B = true := by
  unfold bigAt
  rw [show evOrbit first K = some s from h]
  unfold big at hB
  split at hB
  · simpa only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] using hB
  · cases hB

def s0 : RS := first
def s1 : RS := after% KRun.dbl event 13 s0
def s2 : RS := after% KRun.dbl event 13 s1
def s3 : RS := after% KRun.dbl event 13 s2
def s4 : RS := after% KRun.dbl event 13 s3
def s5 : RS := after% KRun.dbl event 13 s4
def s6 : RS := after% KRun.dbl event 13 s5
def s7 : RS := after% KRun.dbl event 13 s6
def s8 : RS := after% KRun.dbl event 13 s7
def s9 : RS := after% KRun.dbl event 13 s8
def s10 : RS := after% KRun.dbl event 13 s9
def s11 : RS := after% KRun.dbl event 13 s10
def s12 : RS := after% KRun.dbl event 13 s11
def s13 : RS := after% KRun.dbl event 13 s12
def s14 : RS := after% KRun.dbl event 13 s13
def s15 : RS := after% KRun.dbl event 13 s14
def s16 : RS := after% KRun.dbl event 13 s15

theorem h1 : evOrbit' 8192 s0 = some s1 := stage (it := evOrbit') (n := 0) (j := 13) event_one event_add rfl (by decide +kernel) rfl
theorem h2 : evOrbit' 16384 s0 = some s2 := stage (it := evOrbit') (n := 8192) (j := 13) event_one event_add h1 (by decide +kernel) rfl
theorem h3 : evOrbit' 24576 s0 = some s3 := stage (it := evOrbit') (n := 16384) (j := 13) event_one event_add h2 (by decide +kernel) rfl
theorem h4 : evOrbit' 32768 s0 = some s4 := stage (it := evOrbit') (n := 24576) (j := 13) event_one event_add h3 (by decide +kernel) rfl
theorem h5 : evOrbit' 40960 s0 = some s5 := stage (it := evOrbit') (n := 32768) (j := 13) event_one event_add h4 (by decide +kernel) rfl
theorem h6 : evOrbit' 49152 s0 = some s6 := stage (it := evOrbit') (n := 40960) (j := 13) event_one event_add h5 (by decide +kernel) rfl
theorem h7 : evOrbit' 57344 s0 = some s7 := stage (it := evOrbit') (n := 49152) (j := 13) event_one event_add h6 (by decide +kernel) rfl
theorem h8 : evOrbit' 65536 s0 = some s8 := stage (it := evOrbit') (n := 57344) (j := 13) event_one event_add h7 (by decide +kernel) rfl
theorem h9 : evOrbit' 73728 s0 = some s9 := stage (it := evOrbit') (n := 65536) (j := 13) event_one event_add h8 (by decide +kernel) rfl
theorem h10 : evOrbit' 81920 s0 = some s10 := stage (it := evOrbit') (n := 73728) (j := 13) event_one event_add h9 (by decide +kernel) rfl
theorem h11 : evOrbit' 90112 s0 = some s11 := stage (it := evOrbit') (n := 81920) (j := 13) event_one event_add h10 (by decide +kernel) rfl
theorem h12 : evOrbit' 98304 s0 = some s12 := stage (it := evOrbit') (n := 90112) (j := 13) event_one event_add h11 (by decide +kernel) rfl
theorem h13 : evOrbit' 106496 s0 = some s13 := stage (it := evOrbit') (n := 98304) (j := 13) event_one event_add h12 (by decide +kernel) rfl
theorem h14 : evOrbit' 114688 s0 = some s14 := stage (it := evOrbit') (n := 106496) (j := 13) event_one event_add h13 (by decide +kernel) rfl
theorem h15 : evOrbit' 122880 s0 = some s15 := stage (it := evOrbit') (n := 114688) (j := 13) event_one event_add h14 (by decide +kernel) rfl
theorem h16 : evOrbit' 131072 s0 = some s16 := stage (it := evOrbit') (n := 122880) (j := 13) event_one event_add h15 (by decide +kernel) rfl

/-- **The first 131,072 events do not halt, and the machine does not halt in its first 10^586 steps** (kernel). -/
theorem long_run : evOrbit first 131072 ≠ none ∧ ∃ c, steps (10 ^ 586) init = some c :=
  ⟨fun h => Option.some_ne_none _ (show some s16 = none from h16.symm.trans h),
    H134427.long_run 131072 (10 ^ 586) (bigAt_of h16 (by decide +kernel)) _ (Nat.le_refl _)⟩

end H134427.LongKernel
