import OrbitTails

/-! The numbers of `OrbitLong.lean`, in a file of their own so that they are compiled before `native_decide` runs. -/

namespace H176107

/-- `10^67,075,000`, a little less than the time of the round after the `2^28`-th. -/
def longN : Nat := 10 ^ 67075000

def longOK : Bool := passes 100000 orbitTails 24 longN

end H176107
