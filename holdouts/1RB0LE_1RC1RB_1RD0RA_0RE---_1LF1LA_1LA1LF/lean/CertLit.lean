import CertIO
import Lean

/-! `nat_file% "path" skip`: the number whose little-endian bytes are the file `path` without its first `skip`
bytes, as a literal.  Used for the packed states and the hints of the segment theorems. -/

open Lean Elab Term in
elab "nat_file% " path:str skip:num : term => do
  let n ← (H58953.readNat path.getString skip.getNat : IO Nat)
  return mkRawNatLit n
