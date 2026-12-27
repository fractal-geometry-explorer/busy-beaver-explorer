import Phase

/-! # The first configurations of the orbit, evaluated

The values were computed by `py/phasemap.py`, which is checked against the machine itself. -/

namespace H132322

#guard orbit 0 == some (7, 103, 1)
#guard orbit 1 == some (16, 3493, 0)
#guard orbit 2 == some (36, 7177911, 3)
#guard orbit 3 == some (47, 62632, 268407417)
#guard orbit 4 == some (58, 6520, 549757910576)
#guard orbit 5 == some (120, 54449536542762336256, 65536)
#guard orbit 6 == some (209, 121694302882945770183643419360447, 1152921504606846928)
#guard ((orbit 200).map fun p => (p.1, p.2.1 % 1000000007, p.2.2 % 1000000007)) == some (13110, 196095, 339314851)

#print axioms halts_iff

end H132322
