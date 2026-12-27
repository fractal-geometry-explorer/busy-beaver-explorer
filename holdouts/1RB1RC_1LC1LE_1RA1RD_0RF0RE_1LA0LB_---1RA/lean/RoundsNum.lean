import RoundsFast

/-! The numbers of `RoundsLong.lean`, in a file of their own so that they are compiled before `native_decide` runs. -/

namespace H174634

/-- `10^189,076,000`, a little less than the time of the round after the `2^29`-th. -/
def longN : Nat := 10 ^ 189076000

def longOK : Bool := passes 25 268000000 longN

end H174634
