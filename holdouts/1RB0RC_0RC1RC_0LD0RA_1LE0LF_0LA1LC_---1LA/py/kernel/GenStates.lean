import ExecData

/-! Prints the configurations of the runs checked by the kernel-only proof, every 5,000 executor moves (the
input of `gen_parts.py`).  Run from `lean/` by `check_kernel.sh`: `lean ../py/kernel/GenStates.lean`, writing
`kstates/{rule8,arrive,period}.txt`.  Untrusted: the kernel rechecks every piece. -/
namespace H65826
open TM

def pB (b : Bool) : String := if b then "1" else "0"
def pW (w : List Bool) : String := "[" ++ ", ".intercalate (w.map (fun b => if b then "true" else "false")) ++ "]"
def pL (a : List Nat) : String := "[" ++ ", ".intercalate (a.map toString) ++ "]"
def pTok : Tok → String
  | .cell b => if b then "c1" else "c0"
  | .blk w n => s!"(.blk {pW w} ⟨{n.c}, {pL n.a}⟩)"
def pToks (t : List Tok) : String := "[" ++ ", ".intercalate (t.map pTok) ++ "]"
def pSt : St → String
  | .A => ".A" | .B => ".B" | .C => ".C" | .D => ".D" | .E => ".E" | .F => ".F"
def pS (S : SCfg) : String := s!"⟨{pToks S.l}, {pToks S.r}, {pSt S.st}⟩"

/-- run `n` chunks of `k` moves (last chunk `last`), print each state on one line -/
partial def chunks (T : Tbl) (k : Nat) (total : Nat) (S : SCfg) (acc : Array String) : Option (Array String) :=
  if total == 0 then some acc else
  let m := min k total
  match run T m S with
  | none => none
  | some S' => chunks T k (total - m) S' (acc.push s!"{m} {pS S'}")
end H65826
namespace H65826
def dump (name : String) (S0 : SCfg) (total : Nat) : IO Unit := do
  match chunks T 5000 total S0 #[] with
  | none => IO.println s!"FAIL {name}"
  | some a => IO.FS.writeFile s!"kstates/{name}.txt" ("\n".intercalate (pS S0 :: a.toList))
#eval dump "arrive" ⟨[], [], .A⟩ 5037044
#eval dump "period" ⟨[], cycToks ⟨65, [2]⟩, .E⟩ 5581714
#eval do
  match chunks T0 5000 201007 ⟨[], symK false 0 rule8, .E⟩ #[] with
  | none => IO.println "FAIL rule8"
  | some a => IO.FS.writeFile "kstates/rule8.txt" ("\n".intercalate (pS ⟨[], symK false 0 rule8, .E⟩ :: a.toList))
end H65826
