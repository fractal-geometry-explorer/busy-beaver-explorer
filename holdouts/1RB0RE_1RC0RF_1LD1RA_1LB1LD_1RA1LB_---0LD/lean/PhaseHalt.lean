import PhaseMap

/-!
# 1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD: gaps from which it halts

The first tail of the run, `1^8`, does lead to a halt for infinitely many gaps.  So no argument that looks at the
tail alone, and allows every gap, can show that the machine runs forever: it has to use the gaps of the real run.
-/

namespace H66128

open TM

/-- The tail `1^8`, the first tail of the run from blank tape (there with gap 6). -/
def ones8 : List Bool := List.replicate 8 true

/-- A gap that spells the halting word of 171 residues found by `py/freehalt.py`. -/
def haltGap : Nat := 4515904435599493307212270264942599033139437317347876

theorem haltGap_phases : phases 10000 171 haltGap ones8 = .halt := by decide +kernel

/-- **A halt for infinitely many gaps.**  From `0^inf B> 0 1 0^X 1^8 0^inf` the machine halts for every
`X = haltGap + 2^174 H`. -/
theorem halts_of_gap (H : Nat) : TM.Halts trans (S (haltGap + 8 * 2 ^ 171 * H) ones8) := by
  have hs := phases_spec 10000 171 (haltGap + 8 * 2 ^ 171 * H) ones8
    (Nat.le_trans (by decide : 24 ≤ haltGap) (Nat.le_add_right _ _))
  rw [phases_shift _ _ _ _ _ (by decide : 11 ≤ haltGap), haltGap_phases] at hs
  exact hs

/-- 256 phases of the run from blank tape, by Lean's kernel alone: no halt in 10^90 steps. -/
theorem no_halt_256_phases : ∃ c, steps (10 ^ 90) init = some c :=
  no_halt_of_fast (f := 10000) (t := 8) (by decide +kernel)

end H66128
