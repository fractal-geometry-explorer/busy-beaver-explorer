import Leap

/-! The numbers of `LeapLong.lean`, in a file of their own so that they are compiled before `native_decide` runs. -/

namespace H132148

/-- A little less than the time of the drain that starts after 7,000,003 leaps. -/
def farN : Nat := 10 ^ 269000

def farOK : Bool := passes 7000003 farN

end H132148
