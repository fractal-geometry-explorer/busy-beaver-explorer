import MapFast

/-! The numbers of `MapLong.lean`, in a file of their own so that they are compiled before `native_decide` runs. -/

namespace H48788

/-- `10^134,151,000`, a little less than the time of the E-step after the `2^29`-th. -/
def longN : Nat := 10 ^ 134151000

def longOK : Bool := passes 25 longN

end H48788
