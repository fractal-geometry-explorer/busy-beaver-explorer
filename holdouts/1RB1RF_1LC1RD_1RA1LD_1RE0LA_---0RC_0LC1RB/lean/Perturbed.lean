import Machine

/-!
# Counter configurations that halt

This machine runs, step for step, the same tape as its twin 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD (state D
here is state D there; `lean/Twin.lean` of the twin).  At the left end that run shows the tapes
`D> 0 b (ba)^n1 s1 (ba)^n2 s2 ... (ba)^nk sk 1^4` (`a = 10`, `b = 1110`, separators `s` in `a, b, ab, bb`, the
base-4 digits 0..3).  The two tapes below have exactly that form, with short blocks, and this machine halts from
them (E reads 0), as the twin does from the same tapes (its own `Perturbed.lean`).  So no invariant that looks only
at the shape of the tape (the digits and which defects sit where) can prove that this machine never halts: the
lengths of the blocks the actual run produces matter.  Found by the closed-defect-set screen of 5 December 2026,
checked with a plain C simulator.
-/

namespace H110862

open TM

def wa : List Bool := [true, false]
def wb : List Bool := [true, true, true, false]
/-- The separators, as base-4 digits: `a, b, ab, bb`. -/
def sep : Nat → List Bool
  | 0 => wa
  | 1 => wb
  | 2 => wa ++ wb
  | _ => wb ++ wb

/-- `D> 0 b (ba)^n1 s(d1) (ba)^n2 s(d2) ... 1^4`, the head on the leading 0: `n1` and then (digit, next block)
pairs, the last digit followed by `1^4`. -/
def counter (n1 : Nat) (ds : List (Nat × Nat)) (last : Nat) : FCfg St :=
  ⟨[], [false] ++ wb ++ (List.replicate n1 (wb ++ wa)).flatten
      ++ (ds.map fun (d, n) => sep d ++ (List.replicate n (wb ++ wa)).flatten).flatten
      ++ sep last ++ [true, true, true, true], .D⟩

/-- Halting read off a bounded evaluation: the run of `n` steps exists and the next step halts. -/
theorem halts_of_eval (c0 : FCfg St) (n : Nat)
    (h : (match fsteps n c0 with | some c => (fstep c).isNone | none => false) = true) :
    TM.Halts trans c0.toCfg := by
  cases e : fsteps n c0 with
  | none => rw [e] at h; cases h
  | some c =>
    rw [e] at h
    refine ⟨n, c.toCfg, ?_, ?_⟩
    · show TM.steps trans n c0.toCfg = _
      rw [FCfg.steps_eq]; show Option.map _ (TM.fsteps trans n c0) = _; rw [show TM.fsteps trans n c0 = some c from e]; rfl
    · show TM.step trans c.toCfg = none
      rw [FCfg.step_eq]
      cases hc : TM.fstep trans c with
      | none => rfl
      | some c' => exact absurd h (by show ¬ ((TM.fstep trans c).isNone = true); rw [hc]; simp)

/-- `D> 0 b (ba)^3 a (ba)^3 a 1^4` (digits 0, 0; blocks 3, 3) halts: step 78,382 is the halting transition E0. -/
theorem counter_3_0_3_0_halts : TM.Halts trans (counter 3 [(0, 3)] 0).toCfg :=
  halts_of_eval _ 78381 (by native_decide)

/-- `D> 0 b (ba)^7 a (ba)^4 a 1^4` (digits 0, 0; blocks 7, 4) halts: step 210,159 is the halting transition E0. -/
theorem counter_7_0_4_0_halts : TM.Halts trans (counter 7 [(0, 4)] 0).toCfg :=
  halts_of_eval _ 210158 (by native_decide)

end H110862
