import QueueRun

/-! # No halt in the first 10^25 steps, for the three machines with this table

By compiled evaluation (`native_decide`) of the queue run of `QueueRun.lean`: from the empty tape to the 30th cycle
start with rounds jumped, then 1,000,000 cycles on the two ends of the row. The steps are counted from below (about half
of them). State A is this machine; `1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---` and
`1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB` are the same table started in state C (in a mirror) and in state D
(`Siblings.lean`). Check with `check_big.sh`, which loads compiled code: about 4 minutes. -/

namespace H29687

open TM

/-- Does the count come to `k` steps or more? -/
def countsTo (q : St) (goal r k : Nat) : Bool :=
  match countQ q goal r with
  | some n => decide (k ≤ n)
  | none => false

theorem countsTo_spec {q : St} {goal r k : Nat} (h : countsTo q goal r k = true) :
    ∃ c, steps k (blankCfg q) = some c := by
  unfold countsTo at h
  split at h
  · next n hn => exact countQ_spec hn (of_decide_eq_true h)
  · cases h

theorem far_A : ∃ c, steps (10 ^ 25) (blankCfg .A) = some c :=
  countsTo_spec (goal := 20834241) (r := 1000000) (by native_decide)
theorem far_C : ∃ c, steps (10 ^ 25) (blankCfg .C) = some c :=
  countsTo_spec (goal := 21551587) (r := 1000000) (by native_decide)
theorem far_D : ∃ c, steps (10 ^ 25) (blankCfg .D) = some c :=
  countsTo_spec (goal := 21905712) (r := 1000000) (by native_decide)

end H29687

#print axioms H29687.far_A
#print axioms H29687.far_C
#print axioms H29687.far_D
