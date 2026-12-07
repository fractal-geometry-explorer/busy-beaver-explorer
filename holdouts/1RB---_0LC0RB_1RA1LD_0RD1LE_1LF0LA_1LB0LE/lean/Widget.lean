import CounterEv

/-!
# 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE: visits of a counter with one widget

A widget is a 3-cell group between tokens (`011`, `010`, `000`, `001`, `110`), which shifts the token grid behind it
by one cell. These are the visit rules for a widget in front of a token, as corollaries of R1-R7. `U S` stands for
a visit of `110 S`.
-/

namespace H130321

open TM

def wD : List Bool := [true, true, false, false]
def wo : List Bool := [false, true, true, false]
def wi : List Bool := [false, false, true, false]

/-- `V(011 S) = 001 S`. -/
theorem v011 (S : Tape) : Visit (app [false, true, true] S) (app [false, false, true] S) := r1 (app [true] S)
/-- `V(010 S) = 000 S`. -/
theorem v010 (S : Tape) : Visit (app [false, true, false] S) (app [false, false, false] S) := r1 (app [false] S)
/-- `V(000 S) = 011 S`. -/
theorem v000 (S : Tape) : Visit (app [false, false, false] S) (app [false, true, true] S) := r2 S
/-- `V(001 D S) = o 110 V(S)`. -/
theorem v001D {S S' : Tape} (h : Visit S S') :
    Visit (app [false, false, true] (app wD S)) (app wo (app [true, true, false] S')) := r6 S S' h
/-- `V(001 o S) = o U(S)`. -/
theorem v001o {S S' : Tape} (h : Visit (app [true, true, false] S) S') :
    Visit (app [false, false, true] (app wo S)) (app wo S') := r3 (app [true, true, false] S) S' h
/-- `V(001 i S) = o 000 S`. -/
theorem v001i (S : Tape) : Visit (app [false, false, true] (app wi S)) (app wo (app [false, false, false] S)) :=
  r3 (app [false, true, false] S) _ (v010 S)
/-- `U(D S) = D U(V S)`. -/
theorem uD {S S1 S2 : Tape} (h1 : Visit S S1) (h2 : Visit (app [true, true, false] S1) S2) :
    Visit (app [true, true, false] (app wD S)) (app wD S2) := r7 S S1 S2 h1 h2
/-- `U(o S) = D V(U S)`. -/
theorem uo {S S1 S2 : Tape} (h1 : Visit (app [true, true, false] S) S1) (h2 : Visit S1 S2) :
    Visit (app [true, true, false] (app wo S)) (app wD S2) := r4 (app [true, true, false] S) S1 S2 h1 h2
/-- `U(i S) = D 011 S`. -/
theorem ui (S : Tape) : Visit (app [true, true, false] (app wi S)) (app wD (app [false, true, true] S)) :=
  r4 (app [false, true, false] S) _ _ (v010 S) (v000 S)

end H130321
