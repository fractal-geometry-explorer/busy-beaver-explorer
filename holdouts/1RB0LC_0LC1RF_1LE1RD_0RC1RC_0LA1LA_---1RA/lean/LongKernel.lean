import Orbit
import TM.KRun

/-!
# No halt in the first 10^25384 steps, by Lean's kernel alone

`kn` is the map `next` of `Map.lean` without the step counts, with its results as numerals, so that Lean's kernel can run
it far (`TM/KRun.lean`).  Here 131,072 events are run from `U(4, 3)`; the time of the event after them gives the bound.
-/

set_option Elab.async false

namespace H13743.LongKernel

open TM TM.KRun

deriving instance Inhabited, Lean.ToExpr for Tag

/-- The event with its counts as numerals. -/
def emit (F : Tag) (a b : Nat) : Option (Tag × Nat × Nat) :=
  force a fun a => force b fun b => match F with
    | .U => some (.U, a, b)
    | .V => some (.V, a, b)

theorem emit_eq (F : Tag) (a b : Nat) : emit F a b = some (F, a, b) := by cases F <;> simp only [emit, force_eq]

def kn : Tag × Nat × Nat → Option (Tag × Nat × Nat)
  | (F, a, b) =>
    match next F a b with
    | some (F', a', b', _) => emit F' a' b'
    | none => none

theorem kn_sound {F F' : Tag} {a b a' b' : Nat} (h : kn (F, a, b) = some (F', a', b')) :
    ∃ t, steps t (Ev F a b) = some (Ev F' a' b') := by
  simp only [kn] at h
  split at h
  · rename_i F₁ a₁ b₁ t hn
    rw [emit_eq] at h
    cases h
    exact ⟨t, next_sound F a b _ hn⟩
  · cases h

theorem iter_sound : ∀ n s t, iter kn n s = some t → ∃ m, steps m (Ev s.1 s.2.1 s.2.2) = some (Ev t.1 t.2.1 t.2.2)
  | 0, s, t, h => by cases h; exact ⟨0, rfl⟩
  | n + 1, s, t, h => by
    cases hs : kn s with
    | none => simp only [KRun.iter, hs, Option.bind] at h; cases h
    | some r =>
      simp only [KRun.iter, hs, Option.bind] at h
      obtain ⟨m₁, h₁⟩ := kn_sound hs
      obtain ⟨m₂, h₂⟩ := iter_sound n r t h
      exact ⟨m₁ + m₂, steps_seq trans h₁ h₂⟩

/-- The next event is defined and `N` steps away or more. -/
def far (N : Nat) (s : Tag × Nat × Nat) : Bool :=
  match next s.1 s.2.1 s.2.2 with
  | some (_, _, _, t) => Nat.ble N t
  | none => false

theorem no_halt_of_iter {n N : Nat} {s : Tag × Nat × Nat} (h : iter kn n (.U, 4, 3) = some s) (hN : far N s = true) :
    ∃ c, steps N init = some c := by
  obtain ⟨m, hm⟩ := iter_sound n _ _ h
  simp only [far] at hN
  split at hN
  · rename_i F a b t hn
    have hr : steps (118 + m + t) init = some (Ev F a b) :=
      steps_seq trans (steps_seq trans init_U hm) (next_sound _ _ _ _ hn)
    have hN := Nat.ble_eq.mp hN
    refine steps_le trans (c'' := Ev F a b) (b := 118 + m + t - N) ?_
    rw [show N + (118 + m + t - N) = 118 + m + t by omega]
    exact hr
  · cases hN

def s0 : Tag × Nat × Nat := (.U, 4, 3)
def s1 : Tag × Nat × Nat := after% KRun.dbl kn 12 s0
def s2 : Tag × Nat × Nat := after% KRun.dbl kn 12 s1
def s3 : Tag × Nat × Nat := after% KRun.dbl kn 12 s2
def s4 : Tag × Nat × Nat := after% KRun.dbl kn 12 s3
def s5 : Tag × Nat × Nat := after% KRun.dbl kn 12 s4
def s6 : Tag × Nat × Nat := after% KRun.dbl kn 12 s5
def s7 : Tag × Nat × Nat := after% KRun.dbl kn 12 s6
def s8 : Tag × Nat × Nat := after% KRun.dbl kn 12 s7
def s9 : Tag × Nat × Nat := after% KRun.dbl kn 12 s8
def s10 : Tag × Nat × Nat := after% KRun.dbl kn 12 s9
def s11 : Tag × Nat × Nat := after% KRun.dbl kn 12 s10
def s12 : Tag × Nat × Nat := after% KRun.dbl kn 12 s11
def s13 : Tag × Nat × Nat := after% KRun.dbl kn 12 s12
def s14 : Tag × Nat × Nat := after% KRun.dbl kn 12 s13
def s15 : Tag × Nat × Nat := after% KRun.dbl kn 12 s14
def s16 : Tag × Nat × Nat := after% KRun.dbl kn 12 s15
def s17 : Tag × Nat × Nat := after% KRun.dbl kn 12 s16
def s18 : Tag × Nat × Nat := after% KRun.dbl kn 12 s17
def s19 : Tag × Nat × Nat := after% KRun.dbl kn 12 s18
def s20 : Tag × Nat × Nat := after% KRun.dbl kn 12 s19
def s21 : Tag × Nat × Nat := after% KRun.dbl kn 12 s20
def s22 : Tag × Nat × Nat := after% KRun.dbl kn 12 s21
def s23 : Tag × Nat × Nat := after% KRun.dbl kn 12 s22
def s24 : Tag × Nat × Nat := after% KRun.dbl kn 12 s23
def s25 : Tag × Nat × Nat := after% KRun.dbl kn 12 s24
def s26 : Tag × Nat × Nat := after% KRun.dbl kn 12 s25
def s27 : Tag × Nat × Nat := after% KRun.dbl kn 12 s26
def s28 : Tag × Nat × Nat := after% KRun.dbl kn 12 s27
def s29 : Tag × Nat × Nat := after% KRun.dbl kn 12 s28
def s30 : Tag × Nat × Nat := after% KRun.dbl kn 12 s29
def s31 : Tag × Nat × Nat := after% KRun.dbl kn 12 s30
def s32 : Tag × Nat × Nat := after% KRun.dbl kn 12 s31

theorem h1 : iter kn 4096 s0 = some s1 := stage (it := iter kn) (n := 0) (j := 12) iter_one iter_add rfl (by decide +kernel) rfl
theorem h2 : iter kn 8192 s0 = some s2 := stage (it := iter kn) (n := 4096) (j := 12) iter_one iter_add h1 (by decide +kernel) rfl
theorem h3 : iter kn 12288 s0 = some s3 := stage (it := iter kn) (n := 8192) (j := 12) iter_one iter_add h2 (by decide +kernel) rfl
theorem h4 : iter kn 16384 s0 = some s4 := stage (it := iter kn) (n := 12288) (j := 12) iter_one iter_add h3 (by decide +kernel) rfl
theorem h5 : iter kn 20480 s0 = some s5 := stage (it := iter kn) (n := 16384) (j := 12) iter_one iter_add h4 (by decide +kernel) rfl
theorem h6 : iter kn 24576 s0 = some s6 := stage (it := iter kn) (n := 20480) (j := 12) iter_one iter_add h5 (by decide +kernel) rfl
theorem h7 : iter kn 28672 s0 = some s7 := stage (it := iter kn) (n := 24576) (j := 12) iter_one iter_add h6 (by decide +kernel) rfl
theorem h8 : iter kn 32768 s0 = some s8 := stage (it := iter kn) (n := 28672) (j := 12) iter_one iter_add h7 (by decide +kernel) rfl
theorem h9 : iter kn 36864 s0 = some s9 := stage (it := iter kn) (n := 32768) (j := 12) iter_one iter_add h8 (by decide +kernel) rfl
theorem h10 : iter kn 40960 s0 = some s10 := stage (it := iter kn) (n := 36864) (j := 12) iter_one iter_add h9 (by decide +kernel) rfl
theorem h11 : iter kn 45056 s0 = some s11 := stage (it := iter kn) (n := 40960) (j := 12) iter_one iter_add h10 (by decide +kernel) rfl
theorem h12 : iter kn 49152 s0 = some s12 := stage (it := iter kn) (n := 45056) (j := 12) iter_one iter_add h11 (by decide +kernel) rfl
theorem h13 : iter kn 53248 s0 = some s13 := stage (it := iter kn) (n := 49152) (j := 12) iter_one iter_add h12 (by decide +kernel) rfl
theorem h14 : iter kn 57344 s0 = some s14 := stage (it := iter kn) (n := 53248) (j := 12) iter_one iter_add h13 (by decide +kernel) rfl
theorem h15 : iter kn 61440 s0 = some s15 := stage (it := iter kn) (n := 57344) (j := 12) iter_one iter_add h14 (by decide +kernel) rfl
theorem h16 : iter kn 65536 s0 = some s16 := stage (it := iter kn) (n := 61440) (j := 12) iter_one iter_add h15 (by decide +kernel) rfl
theorem h17 : iter kn 69632 s0 = some s17 := stage (it := iter kn) (n := 65536) (j := 12) iter_one iter_add h16 (by decide +kernel) rfl
theorem h18 : iter kn 73728 s0 = some s18 := stage (it := iter kn) (n := 69632) (j := 12) iter_one iter_add h17 (by decide +kernel) rfl
theorem h19 : iter kn 77824 s0 = some s19 := stage (it := iter kn) (n := 73728) (j := 12) iter_one iter_add h18 (by decide +kernel) rfl
theorem h20 : iter kn 81920 s0 = some s20 := stage (it := iter kn) (n := 77824) (j := 12) iter_one iter_add h19 (by decide +kernel) rfl
theorem h21 : iter kn 86016 s0 = some s21 := stage (it := iter kn) (n := 81920) (j := 12) iter_one iter_add h20 (by decide +kernel) rfl
theorem h22 : iter kn 90112 s0 = some s22 := stage (it := iter kn) (n := 86016) (j := 12) iter_one iter_add h21 (by decide +kernel) rfl
theorem h23 : iter kn 94208 s0 = some s23 := stage (it := iter kn) (n := 90112) (j := 12) iter_one iter_add h22 (by decide +kernel) rfl
theorem h24 : iter kn 98304 s0 = some s24 := stage (it := iter kn) (n := 94208) (j := 12) iter_one iter_add h23 (by decide +kernel) rfl
theorem h25 : iter kn 102400 s0 = some s25 := stage (it := iter kn) (n := 98304) (j := 12) iter_one iter_add h24 (by decide +kernel) rfl
theorem h26 : iter kn 106496 s0 = some s26 := stage (it := iter kn) (n := 102400) (j := 12) iter_one iter_add h25 (by decide +kernel) rfl
theorem h27 : iter kn 110592 s0 = some s27 := stage (it := iter kn) (n := 106496) (j := 12) iter_one iter_add h26 (by decide +kernel) rfl
theorem h28 : iter kn 114688 s0 = some s28 := stage (it := iter kn) (n := 110592) (j := 12) iter_one iter_add h27 (by decide +kernel) rfl
theorem h29 : iter kn 118784 s0 = some s29 := stage (it := iter kn) (n := 114688) (j := 12) iter_one iter_add h28 (by decide +kernel) rfl
theorem h30 : iter kn 122880 s0 = some s30 := stage (it := iter kn) (n := 118784) (j := 12) iter_one iter_add h29 (by decide +kernel) rfl
theorem h31 : iter kn 126976 s0 = some s31 := stage (it := iter kn) (n := 122880) (j := 12) iter_one iter_add h30 (by decide +kernel) rfl
theorem h32 : iter kn 131072 s0 = some s32 := stage (it := iter kn) (n := 126976) (j := 12) iter_one iter_add h31 (by decide +kernel) rfl

/-- **131,072 events after `U(4, 3)` are inside the map, and the machine does not halt in its first 10^25384 steps**
(kernel). -/
theorem long_run : (∃ s, iter kn 131072 (.U, 4, 3) = some s) ∧ ∃ c, steps (10 ^ 25384) init = some c :=
  ⟨⟨_, h32⟩, no_halt_of_iter h32 (by decide +kernel)⟩

end H13743.LongKernel
