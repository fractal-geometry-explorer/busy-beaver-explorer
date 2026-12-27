import EpochFast

/-! The numbers of `EpochLong.lean`, in a file of their own so that they are compiled before `native_decide` runs. -/

namespace H89641

/-- `10^13352000`, a little less than the time of the epoch after the `2^24`-th. -/
def longN : Nat := 10 ^ 13352000

def longOK : Bool := passes 1000000 20 longN

end H89641
