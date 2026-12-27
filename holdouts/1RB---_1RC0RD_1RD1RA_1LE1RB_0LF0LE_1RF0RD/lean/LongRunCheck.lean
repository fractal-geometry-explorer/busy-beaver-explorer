import Lean
import LongRun

/-!
# No halt in the first 10^50606 steps

`LongRun.lean` gives one round (from one overflow to the next) as a few operations on numbers.  Here Lean's kernel runs
2^15 = 32,768 rounds, in eight theorems of 4,096 rounds each (and one round more), so that it can drop its memory in between.  The numbers in
between have up to 168,000 bits; `after%` writes them into the statements (it only finds them, the kernel checks them).
-/

set_option Elab.async false

namespace H140108

open Lean Elab Term Meta

/-- `after% k s`: the value of `rounds k s`, as numerals. -/
elab "after% " k:num s:ident : term => do
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat))
  let e ← elabTermEnsuringType (← `((rounds $k $s).getD (0, 0, 0))) ty
  synthesizeSyntheticMVarsNoPostponing
  let v ← unsafe evalExpr (Nat × Nat × Nat) ty (← instantiateMVars e)
  return toExpr v

def s0 : Nat × Nat × Nat := (45, 46, 35183822576035)
def s1 : Nat × Nat × Nat := after% 12 s0
def s2 : Nat × Nat × Nat := after% 12 s1
def s3 : Nat × Nat × Nat := after% 12 s2
def s4 : Nat × Nat × Nat := after% 12 s3
def s5 : Nat × Nat × Nat := after% 12 s4
def s6 : Nat × Nat × Nat := after% 12 s5
def s7 : Nat × Nat × Nat := after% 12 s6
def s8 : Nat × Nat × Nat := after% 12 s7
def s9 : Nat × Nat × Nat := after% 0 s8

theorem r1 : rounds 12 s0 = some s1 := by decide +kernel
theorem r2 : rounds 12 s1 = some s2 := by decide +kernel
theorem r3 : rounds 12 s2 = some s3 := by decide +kernel
theorem r4 : rounds 12 s3 = some s4 := by decide +kernel
theorem r5 : rounds 12 s4 = some s5 := by decide +kernel
theorem r6 : rounds 12 s5 = some s6 := by decide +kernel
theorem r7 : rounds 12 s6 = some s7 := by decide +kernel
theorem r8 : rounds 12 s7 = some s8 := by decide +kernel
theorem r9 : rounds 0 s8 = some s9 := by decide +kernel

theorem start : orbit 66 = some s0 := by decide +kernel

/-- `rounds_spec` for a value `s'` found by the kernel. -/
theorem go {k : Nat} {s s' : Nat × Nat × Nat} (e : rounds k s = some s')
    (h : Nice s.1 s.2.1 s.2.2 ∧ ∃ t, steps t init = some (PN s.1 s.2.1 s.2.2)) :
    Nice s'.1 s'.2.1 s'.2.2 ∧ ∃ t, steps t init = some (PN s'.1 s'.2.1 s'.2.2) := by
  obtain ⟨hn, t, ht⟩ := h
  obtain ⟨hn', u, hu⟩ := rounds_spec k hn e
  exact ⟨hn', t + u, TM.steps_seq trans ht hu⟩

theorem s9_reached : Nice s9.1 s9.2.1 s9.2.2 ∧ ∃ t, steps t init = some (PN s9.1 s9.2.1 s9.2.2) := by
  obtain ⟨t, -, ht⟩ := orbit_reach 66 _ _ _ start
  exact go r9 (go r8 (go r7 (go r6 (go r5 (go r4 (go r3 (go r2 (go r1 ⟨by unfold Nice; decide, t, ht⟩))))))))

theorem s9_size : s9.1 = 168101 ∧ s9.2.1 = 168112 := by decide +kernel

/-- **The machine does not halt in the first 10^50606 steps from blank tape** (kernel). -/
theorem long_run : ∃ s c, 10 ^ 50606 ≤ s ∧ steps s init = some c := by
  obtain ⟨hn, hr⟩ := s9_reached
  obtain ⟨h1, h2⟩ := s9_size
  obtain ⟨s, c, hs, hc⟩ := long_of_nice hn (by rw [h1, h2]; omega) hr
  rw [h2] at hs
  exact ⟨s, c, Nat.le_trans (by decide +kernel) hs, hc⟩

end H140108
