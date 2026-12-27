import Bound

/-!
Prints the states for `py/gen_kbound.py`: `lean KDump.lean > dump.txt` (after `check.sh`; about a minute) writes
`S visit m step region` at every 500th visit after the visit after 200 steps and at visit 167,881, and `EV` lines at
the events.
-/

namespace H181043

def bs (r : List Bool) : String := String.ofList (r.map fun b => if b then '1' else '0')

def dump : Nat → Nat → Nat → List Bool → Nat → IO Unit
  | 0, _, _, _, _ => pure ()
  | n + 1, v, m, r, t => do
    match vstep m r with
    | none => IO.println s!"FAIL {v}"
    | some (m', r', d) =>
      if m' < m + 1 then IO.println s!"EV {v + 1} {m} {m'} {r'.length}"
      if (v + 1) % 500 = 0 ∨ v + 1 = 167881 then IO.println s!"S {v + 1} {m'} {t + d} {bs r'}"
      dump n (v + 1) m' r' (t + d)

#eval dump 167881 0 0 r0 200

end H181043
