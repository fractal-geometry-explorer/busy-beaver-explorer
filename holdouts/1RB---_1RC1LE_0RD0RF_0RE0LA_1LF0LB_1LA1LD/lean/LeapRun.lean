import Leap

/-! The numbers of `LeapLong.lean`, in a file of their own so that they are compiled before `native_decide` runs. -/

namespace H26350

/-- A little less than the time of the B phase that starts after 5,000,009 leaps. -/
def farN : Nat := 10 ^ 216000

def farOK : Bool := passes 5000009 farN

end H26350
