import PhaseMap
import TM.KRun

/-!
# No halt in the first 10^1430 steps, by Lean's kernel alone

4,096 phases of the proved phase map from (24, T₀), in 16 parts of `2^8` phases by halving (`fast` in `PhaseMap.lean`), so that
the kernel can drop its memory in between.  The word on the right grows by about six cells a phase, so between the parts it
is one number (`pack`, `unpack`).  `PhaseLong.lean` goes much further with compiled code (`native_decide`).
-/

set_option Elab.async false

namespace H66128.LongKernel

open TM TM.KRun

/-! ## A word as a number -/

/-- The cells of `T` as binary digits after those of `a`, and the number of cells after `k`. -/
def pack : List Bool → Nat → Nat → Nat × Nat
  | [], k, a => (k, a)
  | b :: T, k, a => force (k + 1) fun k => force (2 * a + bif b then 1 else 0) fun a => pack T k a

/-- The last `k` binary digits of `a`, in front of `T`. -/
def unpack : Nat → Nat → List Bool → List Bool
  | 0, _, T => T
  | k + 1, a, T => force (a / 2) fun h => bif a % 2 == 1 then unpack k h (true :: T) else unpack k h (false :: T)

theorem pack_append : ∀ (T : List Bool) (b : Bool) (k a : Nat),
    pack (T ++ [b]) k a = ((pack T k a).1 + 1, 2 * (pack T k a).2 + bif b then 1 else 0)
  | [], b, k, a => by simp only [List.nil_append, pack, force_eq]
  | c :: T, b, k, a => by
    simp only [List.cons_append, pack, force_eq]
    exact pack_append T b _ _

theorem unpack_reverse : ∀ T R : List Bool, unpack (pack T.reverse 0 0).1 (pack T.reverse 0 0).2 R = T.reverse ++ R
  | [], R => rfl
  | b :: T, R => by
    rw [List.reverse_cons, pack_append, List.append_assoc]
    generalize hp : pack T.reverse 0 0 = p
    have ih := unpack_reverse T
    rw [hp] at ih
    simp only [unpack, force_eq]
    cases b
    · rw [show (2 * p.2 + bif false then 1 else 0) % 2 = 0 by rw [Bool.cond_false]; omega,
        show (2 * p.2 + bif false then 1 else 0) / 2 = p.2 by rw [Bool.cond_false]; omega]
      exact ih (false :: R)
    · rw [show (2 * p.2 + bif true then 1 else 0) % 2 = 1 by rw [Bool.cond_true]; omega,
        show (2 * p.2 + bif true then 1 else 0) / 2 = p.2 by rw [Bool.cond_true]; omega]
      exact ih (true :: R)

theorem unpack_pack (T : List Bool) : unpack (pack T 0 0).1 (pack T 0 0).2 [] = T := by
  have := unpack_reverse T.reverse []
  rwa [List.reverse_reverse, List.append_nil] at this

/-! ## The run -/

/-- `2^t` phases on a packed phase start `(X, T.length, T)`. -/
def next (t : Nat) (s : Nat × Nat × Nat) : Option (Nat × Nat × Nat) :=
  match low (fast 10000 t) (2 ^ t) s.1 (unpack s.2.1 s.2.2 []) with
  | .ok X T => force X fun X => match pack T 0 0 with
    | (k, a) => force k fun k => force a fun a => some (X, k, a)
  | _ => none

/-- `n` phases from (24, T₀) do not halt and end at the packed phase start `s`. -/
def At (n : Nat) (s : Nat × Nat × Nat) : Prop := ∃ T, phases 10000 n 24 T₀ = .ok s.1 T ∧ pack T 0 0 = s.2

theorem stage {n t m : Nat} {s s' : Nat × Nat × Nat} (h : At n s) (e : next t s = some s')
    (hm : (n + 2 ^ t == m) = true) : At m s' := by
  obtain ⟨T, h, hT⟩ := h
  simp only [next, force_eq, ← hT, unpack_pack] at e
  split at e
  · rename_i X' T' h'
    cases e
    refine ⟨T', ?_, rfl⟩
    rw [← eq_of_beq hm, phases_add, h]
    exact (low_eq 10000 (2 ^ t) _ (fast_eq 10000 t) s.1 T).symm.trans h'
  · cases e

/-- The rounds of the phase after `n` passed ones take `9 ((X-7)/4)^2` steps. -/
theorem no_halt_of_at {n N : Nat} {s : Nat × Nat × Nat} (h : At n s)
    (hN : Nat.ble N (9 * ((s.1 - 7) / 4 * ((s.1 - 7) / 4))) = true) : ∃ c, steps N init = some c := by
  obtain ⟨T, h, _⟩ := h
  have hs := phases_spec 10000 n 24 T₀ (by omega)
  rw [h] at hs
  obtain ⟨hX, h₁⟩ := hs
  have hN := Nat.ble_eq.mp hN
  rw [← Nat.pow_two] at hN
  exact ReachGe.runs trans (((ReachGe.of_steps trans blank_start).trans trans h₁).trans trans
    ((to_front s.1 T hX).mono trans (show N ≤ _ by omega)) |>.mono trans (Nat.le_add_left _ _))

def s0 : Nat × Nat × Nat := (24, pack T₀ 0 0)

theorem at_start : At 0 s0 := ⟨T₀, rfl, rfl⟩

def s1 : Nat × Nat × Nat := after% next 8 s0
def s2 : Nat × Nat × Nat := after% next 8 s1
def s3 : Nat × Nat × Nat := after% next 8 s2
def s4 : Nat × Nat × Nat := after% next 8 s3
def s5 : Nat × Nat × Nat := after% next 8 s4
def s6 : Nat × Nat × Nat := after% next 8 s5
def s7 : Nat × Nat × Nat := after% next 8 s6
def s8 : Nat × Nat × Nat := after% next 8 s7
def s9 : Nat × Nat × Nat := after% next 8 s8
def s10 : Nat × Nat × Nat := after% next 8 s9
def s11 : Nat × Nat × Nat := after% next 8 s10
def s12 : Nat × Nat × Nat := after% next 8 s11
def s13 : Nat × Nat × Nat := after% next 8 s12
def s14 : Nat × Nat × Nat := after% next 8 s13
def s15 : Nat × Nat × Nat := after% next 8 s14
def s16 : Nat × Nat × Nat := after% next 8 s15

theorem h1 : At 256 s1 := stage (n := 0) (t := 8) at_start (by decide +kernel) rfl
theorem h2 : At 512 s2 := stage (n := 256) (t := 8) h1 (by decide +kernel) rfl
theorem h3 : At 768 s3 := stage (n := 512) (t := 8) h2 (by decide +kernel) rfl
theorem h4 : At 1024 s4 := stage (n := 768) (t := 8) h3 (by decide +kernel) rfl
theorem h5 : At 1280 s5 := stage (n := 1024) (t := 8) h4 (by decide +kernel) rfl
theorem h6 : At 1536 s6 := stage (n := 1280) (t := 8) h5 (by decide +kernel) rfl
theorem h7 : At 1792 s7 := stage (n := 1536) (t := 8) h6 (by decide +kernel) rfl
theorem h8 : At 2048 s8 := stage (n := 1792) (t := 8) h7 (by decide +kernel) rfl
theorem h9 : At 2304 s9 := stage (n := 2048) (t := 8) h8 (by decide +kernel) rfl
theorem h10 : At 2560 s10 := stage (n := 2304) (t := 8) h9 (by decide +kernel) rfl
theorem h11 : At 2816 s11 := stage (n := 2560) (t := 8) h10 (by decide +kernel) rfl
theorem h12 : At 3072 s12 := stage (n := 2816) (t := 8) h11 (by decide +kernel) rfl
theorem h13 : At 3328 s13 := stage (n := 3072) (t := 8) h12 (by decide +kernel) rfl
theorem h14 : At 3584 s14 := stage (n := 3328) (t := 8) h13 (by decide +kernel) rfl
theorem h15 : At 3840 s15 := stage (n := 3584) (t := 8) h14 (by decide +kernel) rfl
theorem h16 : At 4096 s16 := stage (n := 3840) (t := 8) h15 (by decide +kernel) rfl

/-- **The first 4,096 phases do not halt, and the machine does not halt in its first 10^1430 steps** (kernel). -/
theorem long_run : (∃ X T, phases 10000 4096 24 T₀ = .ok X T) ∧ ∃ c, steps (10 ^ 1430) init = some c := by
  refine ⟨?_, no_halt_of_at h16 (by decide +kernel)⟩
  obtain ⟨T, h, _⟩ := h16
  exact ⟨_, T, h⟩

end H66128.LongKernel
