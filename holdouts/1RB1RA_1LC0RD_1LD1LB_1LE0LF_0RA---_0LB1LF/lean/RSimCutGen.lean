import RSimCut

/-!
# The cut points of `RSimFar.lean`

A program, not part of any proof: it makes the run of `RSimCut.lean` one part after the other and appends the
configuration at the end of each part to a file (one line: the part, the steps so far, the configuration).  Started
again with the same file, it goes on from the last line.

    LEAN=lean ../../../tools/lean/check_native.sh . "Machine.lean RSimCut.lean" Machine.lean
    lean RSimCutGen.lean -c out/gen.c && leanc -O3 out/gen.c out/native/*.o -o out/gen     # LEAN_PATH as in check_native.sh
    out/gen 10000000 40 cuts.txt     # moves in a part, number of parts, file; about a minute for a part
-/

open TM TM.RS H99431

def bits (l : List Bool) : String := String.ofList (l.map fun b => if b then '1' else '0')

def sideText (s : RS.Side) : String := " ".intercalate (s.map fun it => bits it.1 ++ ":" ++ toString it.2.a)

/-- The text that `con` reads. -/
def conText (c : Con) : String :=
  let q := match c.q with | .A => "A" | .B => "B" | .C => "C" | .D => "D" | .E => "E" | .F => "F"
  "|".intercalate [q, sideText c.L, bits c.ll, bits c.rr, sideText c.R]

partial def loop (m i k n : Nat) (c : Con) (out : String) : IO Unit := do
  if i ≥ k then return
  let r := part m c
  let s := conText r.1
  if con s ≠ r.1 then throw (IO.userError "the text does not give the configuration back")
  let h ← IO.FS.Handle.mk out .append
  h.putStrLn s!"{i} {n + r.2} {s}"
  loop m (i + 1) k (n + r.2) r.1 out

def main (a : List String) : IO Unit := do
  let [m, k, out] := a | throw (IO.userError "usage: gen MOVES PARTS FILE")
  let mut lines : List String := []
  if ← System.FilePath.pathExists out then lines := (← IO.FS.lines out).toList
  match lines.getLast? with
  | none => loop m.toNat! 0 k.toNat! 0 ⟨[], [], [], [], .A⟩ out
  | some l =>
    let w := l.splitOn " "
    loop m.toNat! (w[0]!.toNat! + 1) k.toNat! w[1]!.toNat! (con (" ".intercalate (w.drop 2))) out
