import Lean
import RoundMap

/-!
# No halt in the first 10^180711 steps

`RoundMap.lean` gives one round as a few operations on numbers.  Here Lean's kernel runs 4,096 rounds, in 8 theorems of
512 rounds each, so that it can drop its memory in between.  The numbers in between have up to 600,310 bits; `after%`
writes them into the statements (it only finds them, the kernel checks them).
-/

set_option Elab.async false

namespace H114206

namespace RoundMap

open TM Lean Elab Term Meta

/-- `after% j s`: the value of `rounds j s`, as numerals. -/
elab "after% " j:num s:ident : term => do
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
  let e ← elabTermEnsuringType (← `((rounds $j $s).getD (0, 0))) ty
  synthesizeSyntheticMVarsNoPostponing
  let v ← unsafe evalExpr (Nat × Nat) ty (← instantiateMVars e)
  return toExpr v

def s0 : Nat × Nat := (2, 4)
def s1 : Nat × Nat := after% 9 s0
def s2 : Nat × Nat := after% 9 s1
def s3 : Nat × Nat := after% 9 s2
def s4 : Nat × Nat := after% 9 s3
def s5 : Nat × Nat := after% 9 s4
def s6 : Nat × Nat := after% 9 s5
def s7 : Nat × Nat := after% 9 s6
def s8 : Nat × Nat := after% 9 s7

theorem e1 : rounds 9 s0 = some s1 := by decide +kernel
theorem e2 : rounds 9 s1 = some s2 := by decide +kernel
theorem e3 : rounds 9 s2 = some s3 := by decide +kernel
theorem e4 : rounds 9 s3 = some s4 := by decide +kernel
theorem e5 : rounds 9 s4 = some s5 := by decide +kernel
theorem e6 : rounds 9 s5 = some s6 := by decide +kernel
theorem e7 : rounds 9 s6 = some s7 := by decide +kernel
theorem e8 : rounds 9 s7 = some s8 := by decide +kernel

theorem start : steps 68 init = some (Z 2 4) := by
  have h : TM.fsteps trans 68 (FCfg.blank .A)
      = some (⟨[false, true, true, true, true, true, true], [false, false, false, false, false, false, true], .B⟩ : FCfg St) := by
    decide +kernel
  show TM.steps trans 68 (FCfg.blank St.A).toCfg = _
  rw [FCfg.steps_eq, h]
  unfold Z BC
  rw [rc_eq 2 4 (by decide)]
  rfl

/-- `rounds_spec` for a value `s'` found by the kernel. -/
theorem go' {j : Nat} {s s' : Nat × Nat} (e : rounds j s = some s') (h : ReachN (s.2 - 4) init (Z s.1 s.2)) :
    ReachN (s'.2 - 4) init (Z s'.1 s'.2) :=
  (h.trans' (rounds_spec j e)).mono (by omega)

theorem h1 : ReachN (s1.2 - 4) init (Z s1.1 s1.2) := go' e1 ⟨68, by decide, start⟩
theorem h2 : ReachN (s2.2 - 4) init (Z s2.1 s2.2) := go' e2 h1
theorem h3 : ReachN (s3.2 - 4) init (Z s3.1 s3.2) := go' e3 h2
theorem h4 : ReachN (s4.2 - 4) init (Z s4.1 s4.2) := go' e4 h3
theorem h5 : ReachN (s5.2 - 4) init (Z s5.1 s5.2) := go' e5 h4
theorem h6 : ReachN (s6.2 - 4) init (Z s6.1 s6.2) := go' e6 h5
theorem h7 : ReachN (s7.2 - 4) init (Z s7.1 s7.2) := go' e7 h6
theorem h8 : ReachN (s8.2 - 4) init (Z s8.1 s8.2) := go' e8 h7

/-- **If the rounds from (2, 4) never stop, the machine never halts from blank tape.** -/
theorem not_halts_of_rounds (h : ∀ n, orbit 2 4 n ≠ none) : ¬ HaltsFromBlank :=
  not_halts_of_orbit ⟨68, by decide, start⟩ h

/-- **The machine does not halt in the first 10^180711 steps from blank tape** (kernel). -/
theorem long_run : ∃ s c, 10 ^ 180711 ≤ s ∧ steps s init = some c := by
  obtain ⟨s, hs, h⟩ := h8
  exact ⟨s, _, Nat.le_trans (by decide +kernel) hs, h⟩

end RoundMap
end H114206
