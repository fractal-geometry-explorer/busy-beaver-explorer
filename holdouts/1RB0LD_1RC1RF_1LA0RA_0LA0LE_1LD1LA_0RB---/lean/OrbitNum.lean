import OrbitFast

/-! The numbers of `OrbitLong.lean`, in a file of their own so that they are compiled before `native_decide` runs. -/

namespace H141950

/-- `10^134151000`, a little less than the time of the macro step after the `2^29`-th. -/
def longN : Nat := 10 ^ 134151000

def longOK : Bool := passes 25 longN

end H141950
