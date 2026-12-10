import TM.RSimCycle

/-! Test of `TM/RSimCycle.lean`: the 2-state bouncer `1RB1LA_1LA1RB` (it fills the tape with 1s, one more cell at
each end per sweep) never halts.  The search finds the period after 16 samples and checks it symbolically. -/

namespace TestCycle
open TM TM.RS

inductive St where
  | A | B
  deriving DecidableEq, Repr, Hashable

def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .A)
  | .B, false => some (true, .L, .A)
  | .B, true => some (true, .R, .B)

theorem bouncer_never_halts : ¬ Halts trans (blankCfg .A) := cycle_ok trans .A 2000000 (by native_decide)

end TestCycle
