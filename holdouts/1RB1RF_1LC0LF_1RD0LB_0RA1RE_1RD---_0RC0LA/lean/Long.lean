import Jump

/-!
# No halt for a long time: the first two epochs in the kernel

The run of `Jump.lean` from both starts through the overflows after 11,853 and 94,887,320 passes (start A) and 2,210 and 13,988,797 passes
(start E).  A pass is at least one step, so none of the four machines halts in its first 94,887,301 (start A) or 13,988,786 (start E) steps;
a pass is in fact far more than one step.  `py/long_run.py` goes on from here in the same way, in pieces, to more than 2^66 and 2^53 passes.
-/

namespace U89727.Jump
open TM U89727

def A1 : Stt := (runJ 1000 a0 0).1
def A2 : Stt := (runJ 1000 (nxt A1) 0).1
def E1 : Stt := (runJ 1000 e0 0).1
def E2 : Stt := (runJ 1000 (nxt E1) 0).1

theorem reach_A1 : Rch 11837 (blankCfg .A) A1.cfg := go' (n := 11737) (f := 1000) start_A (by decide +kernel)
theorem reach_A2 : Rch 94887301 (blankCfg .A) A2.cfg :=
  go' (n := 94875464) (f := 1000) (go_nxt reach_A1 (by decide +kernel)) (by decide +kernel)
theorem reach_E1 : Rch 2202 (blankCfg .E) E1.cfg := go' (n := 2172) (f := 1000) start_E (by decide +kernel)
theorem reach_E2 : Rch 13988786 (blankCfg .E) E2.cfg :=
  go' (n := 13986584) (f := 1000) (go_nxt reach_E1 (by decide +kernel)) (by decide +kernel)

/-- **No halt in the first 94,887,301 steps** of the two machines with start A. -/
theorem lasts_A : Lasts H89727.trans .A 94887301 ∧ Lasts Link.H71717 .A 94887301 := both_A reach_A2
/-- **No halt in the first 13,988,786 steps** of the two machines with start E. -/
theorem lasts_E : Lasts Link.H87823 .A 13988786 ∧ Lasts Link.H149064 .A 13988786 := both_E reach_E2

end U89727.Jump
