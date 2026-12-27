import StackCases

/-! Prints the 5616 cases and their next arrivals, one a line, for `py/stack_steps.py` (about two minutes; not a proof):
`way r e rho v | f | front as z.c^n | k | m`, counts as `c,a,b` for `c + a n + b j`. -/

open H180047 StackCases FrontSteps CountRun

def sc (k : Cnt) : String := s!"{k.c},{k.a},{k.b}"

def table : IO Unit := do
  for (w, i) in ways.zipIdx do for r in List.range w.1.d do for e in List.range 3 do for rho in w.2.2.2 do for v in List.range 12 do
    if let some a := (caseOf w r e rho v).next then
      let front := " ".intercalate (a.front.map fun (x : Block Cnt) => s!"{x.1}.{sc x.2.1}^{sc x.2.2}")
      IO.println s!"{i} {r} {e} {rho} {v} | {a.f} | {front} | {sc a.k} | {sc a.m}"

#eval table
