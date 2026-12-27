import VisitSim

/-! # How a tape answers the head

The head enters a tape `X` from the left and comes back out: `In q q' X Y` says that it enters in state `q`, leaves in state `q'`
and turns `X` into `Y`, whatever is on the left.  Between two events the chain of counters mod 4 and the junk behind it meet the
head once in every second visit, and answer in one of only two ways, `Al` and `Be`.  Kernel only. -/

namespace H136824

open TM

def In (q q' : St) (X Y : Tape) : Prop :=
  ∃ k, ∀ L : Tape, steps k ⟨L, X, q⟩ = some ⟨tail L, cons (L 0) Y, q'⟩

/-- In A out D, in A out D, in C out B, in E out B. -/
def Al (X Y : Tape) : Prop := ∃ x y z, In .A .D X x ∧ In .A .D x y ∧ In .C .B y z ∧ In .E .B z Y

/-- In A out B, in E out B, in A out B, in E out B, in C out D. -/
def Be (X Y : Tape) : Prop :=
  ∃ x y z w, In .A .B X x ∧ In .E .B x y ∧ In .A .B y z ∧ In .E .B z w ∧ In .C .D w Y

end H136824
