import Lean
import RoundMap

/-!
# No halt in the first 10^85093 steps

`RoundMap.lean` gives one round as a few operations on numbers.  Here Lean's kernel runs 2^15 = 32,768 rounds, in eight
theorems of 4,096 rounds each, so that it can drop its memory in between.  The numbers in between have up to 282,677 bits;
`after%` writes them into the statements (it only finds them, the kernel checks them).
-/

set_option Elab.async false

namespace H150065

namespace RoundMap

open TM Lean Elab Term Meta

/-- `after% j s`: the value of `rounds j s`, as numerals. -/
elab "after% " j:num s:ident : term => do
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
  let e ← elabTermEnsuringType (← `((rounds $j $s).getD (0, 0))) ty
  synthesizeSyntheticMVarsNoPostponing
  let v ← unsafe evalExpr (Nat × Nat) ty (← instantiateMVars e)
  return toExpr v

def s0 : Nat × Nat := (8, 72)
def s1 : Nat × Nat := after% 12 s0
def s2 : Nat × Nat := after% 12 s1
def s3 : Nat × Nat := after% 12 s2
def s4 : Nat × Nat := after% 12 s3
def s5 : Nat × Nat := after% 12 s4
def s6 : Nat × Nat := after% 12 s5
def s7 : Nat × Nat := after% 12 s6
def s8 : Nat × Nat := after% 12 s7

theorem r1 : rounds 12 s0 = some s1 := by decide +kernel
theorem r2 : rounds 12 s1 = some s2 := by decide +kernel
theorem r3 : rounds 12 s2 = some s3 := by decide +kernel
theorem r4 : rounds 12 s3 = some s4 := by decide +kernel
theorem r5 : rounds 12 s4 = some s5 := by decide +kernel
theorem r6 : rounds 12 s5 = some s6 := by decide +kernel
theorem r7 : rounds 12 s6 = some s7 := by decide +kernel
theorem r8 : rounds 12 s7 = some s8 := by decide +kernel

theorem start : steps 3065 init = some (Z 8 72) := by
  have h : TM.fsteps trans 3065 (FCfg.blank .A)
      = some (⟨[false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
          [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true], .B⟩ : FCfg St) := by
    decide +kernel
  show TM.steps trans 3065 (FCfg.blank St.A).toCfg = _
  rw [FCfg.steps_eq, h]
  have e : rc 144 = Ew 6 144 (z4 (cons true blank)) := by
    rw [rc_eq 7 144 (by decide)]; rfl
  unfold Z BC
  rw [e]
  rfl

/-- `rounds_spec` for a value `s'` found by the kernel. -/
theorem go {j : Nat} {s s' : Nat × Nat} (e : rounds j s = some s') (h : ReachN (s.2 - 72) init (Z s.1 s.2)) :
    ReachN (s'.2 - 72) init (Z s'.1 s'.2) :=
  (h.trans' (rounds_spec j e)).mono (by omega)

theorem s8_reached : ReachN (s8.2 - 72) init (Z s8.1 s8.2) :=
  go r8 (go r7 (go r6 (go r5 (go r4 (go r3 (go r2 (go r1 ⟨3065, by decide, start⟩)))))))

/-- **If the rounds from (8, 72) never stop, the machine never halts from blank tape.** -/
theorem not_halts_of_rounds (h : ∀ n, orbit 8 72 n ≠ none) : ¬ HaltsFromBlank :=
  not_halts_of_orbit ⟨3065, by decide, start⟩ h

/-- **The machine does not halt in the first 10^85093 steps from blank tape** (kernel). -/
theorem long_run : ∃ s c, 10 ^ 85093 ≤ s ∧ steps s init = some c := by
  obtain ⟨s, hs, h⟩ := s8_reached
  exact ⟨s, _, Nat.le_trans (by decide +kernel) hs, h⟩

end RoundMap
end H150065
