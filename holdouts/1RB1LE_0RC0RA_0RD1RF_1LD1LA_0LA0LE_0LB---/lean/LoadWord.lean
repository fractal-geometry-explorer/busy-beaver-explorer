import FastWord
import Lean

/-!
# A saved word as a definition

`word w "state"` defines `w : List Sg` from the state files of `c/omegafast.cpp`.  Nothing has to be trusted here: the word is only a value,
and the theorem that uses it says that the machine gets there.
-/

namespace H103399.Fast

open Lean Elab Command

partial def bytesNat (b : ByteArray) (i n : Nat) : Nat :=
  if n ≤ 7 then (List.range n).foldr (fun j a => a * 256 + (b.get! (i + j)).toNat) 0 else
  let h := 4 * 2 ^ ((n - 1) / 4).log2
  bytesNat b i h ^^^ bytesNat b (i + h) (n - h) <<< (8 * h)

/-- Up to 2048 bits, written as `0` and `1`, as a number. -/
def bitsNat (b : ByteArray) (i n : Nat) : Nat := (List.range n).foldr (fun j a => a * 2 + (if b.get! (i + j) == 49 then 1 else 0)) 0

/-- The pieces `(is a number, length, value)`, without the zeros at the end of the word. -/
def loadWord (p : String) : IO (Nat × Array (Bool × Nat × Nat)) := do
  let r := (← IO.FS.readFile p).trimAscii.toString
  let mut data := ByteArray.empty
  for i in [0:20] do
    let f := s!"{p}.{r}.{if i < 10 then "0" else ""}{i}"
    if ← System.FilePath.pathExists f then data := data ++ (← IO.FS.readBinFile f)
  let n := bytesNat data 16 8
  let mut i := 24
  let mut out := #[]
  for _ in [0:n] do
    let reg := bytesNat data i 8
    let len := bytesNat data (i + 8) 8
    i := i + 16
    if reg = 1 then
      -- the kernel takes no number that is too long
      let mut j := 0
      while j < len do
        let m := min 16777216 (len - j)
        out := out.push (true, m, bytesNat data (i + j / 8) ((m + 63) / 64 * 8))
        j := j + m
      i := i + (len + 63) / 64 * 8
    else
      let mut j := 0
      while j < len do
        let m := min 2048 (len - j)
        out := out.push (false, m, bitsNat data (i + j) m)
        j := j + m
      i := i + len
  while out.size > 0 && out.back!.2.2 == 0 do out := out.pop
  if out.size > 0 then
    let (k, _, v) := out.back!
    out := out.pop.push (k, v.log2 + 1, v)
  return (r.toNat!, out)

elab "word" n:ident p:str : command => do
  let (r, l) ← loadWord p.getString
  let t := mkConst ``Sg
  let piece (g : Bool × Nat × Nat) :=
    if g.1 then mkApp2 (mkConst ``Sg.reg) (mkRawNatLit g.2.1) (mkRawNatLit g.2.2)
    else mkApp (mkConst ``Sg.raw) (mkApp2 (mkConst ``unb) (mkRawNatLit g.2.1) (mkRawNatLit g.2.2))
  let e := l.foldr (fun g e => mkApp3 (mkConst ``List.cons [0]) t (piece g) e) (mkApp (mkConst ``List.nil [0]) t)
  let name := (← getCurrNamespace) ++ n.getId
  liftCoreM <| addAndCompile <| .defnDecl
    { name, levelParams := [], type := mkApp (mkConst ``List [0]) t, value := e, hints := .opaque, safety := .safe }
  logInfo m!"round {r}, {l.size} pieces"

end H103399.Fast
