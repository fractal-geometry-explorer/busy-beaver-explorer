import Returns

/-!
# 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF halts

A Lean proof of the halt that busycoq's `Return436.v` proves in Coq, with the same recursion (`TM/ReturnWords.lean`).
The count of returns of the head to the left wall has 380 digits; it is four times `cycles` of `Return436.v`, plus 3.
`native_decide`; about 15 seconds with compiled code (`check_halt.sh`).
-/

namespace H147837

/-- The number of returns before the halt. -/
def returns : Nat :=
  32685991857978881876685451914594068434110080542200419613248992428150080458144675296500288650005635059759183618245329043746112664403183427158654150063512548111894011759170603180205820340576495597633267642265847653663481848991243517932901537295051974573120267425645075811041879814938927365049789771619533144959286024171351366288494864715980405882003527646150389885719962920571799663

/-- The machine halts from blank tape. -/
theorem halts : HaltsFromBlank :=
  halts_of_returns (show TM.ReturnWalk.check (10 ^ 15) returns TM.ReturnWalk.seedA = true by native_decide)

end H147837
