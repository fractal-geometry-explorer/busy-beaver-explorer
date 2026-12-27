import ClosedMap

/-! The numbers of `ClosedLong.lean`, in a file of their own so that they are compiled before `native_decide` runs. -/

namespace H165234

/-- A little less than the time of the reset after the 2,500,000th. -/
def farN : Nat := 10 ^ 585000

def farOK : Bool := passes 2500000 farN

end H165234
