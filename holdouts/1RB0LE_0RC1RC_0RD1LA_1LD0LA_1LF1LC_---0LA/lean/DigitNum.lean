import DigitFast

/-! The numbers of `DigitLong.lean`, in a file of their own so that they are compiled before `native_decide` runs. -/

namespace H133227

/-- `10^14,700`, a little less than the time of the pass after the 80,000th turn. -/
def longN : Nat := 10 ^ 14700

def longOK : Bool := passes 8 80000 longN

end H133227
