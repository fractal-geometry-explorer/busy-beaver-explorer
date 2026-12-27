import Seg

/-! Reading packed states and hints from files (`cert/canon.py`, the HINT files of `c/jump.cpp`). -/

namespace H58953

/-- The number with little-endian bytes `b[lo..hi)`. -/
partial def natOfBytes (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0
  else if hi - lo ≤ 8 then
    (List.range (hi - lo)).foldl (fun acc i => acc ||| ((b.get! (lo + i)).toNat <<< (8 * i))) 0
  else
    let mid := (lo + hi) / 2
    natOfBytes b lo mid ||| (natOfBytes b mid hi <<< (8 * (mid - lo)))

def bitsOfString (s : String) : List Bool := s.toList.map (· == '1')

def readNat (path : String) (skip : Nat := 0) : IO Nat := do
  let b ← IO.FS.readBinFile path
  return natOfBytes b skip b.size

/-- The packed state in `prefix.st`, `prefix.u`, `prefix.s`. -/
def readPS (pre : String) : IO PS := do
  let txt ← IO.FS.readFile (pre ++ ".st")
  let ls := (txt.splitOn "\n").toArray
  let hd := (ls[0]!.splitOn " ").toArray
  let p := hd[1]! == "1"
  let r := hd[2]! == "1"
  let a := bitsOfString ls[1]!
  let b := bitsOfString ls[2]!
  let st : AS := match hd[0]! with
    | "T" => .T a p [] r
    | "T2" => .T2 a b p [] r
    | "EO" => .EO a none p
    | _ => .EO a (some b) p
  let u ← readNat (pre ++ ".u")
  let sN ← readNat (pre ++ ".s")
  return { st := st, m := ls[3]!.toNat!, u := u, k := ls[4]!.toNat!, sN := sN }

def descr (ps : PS) : String :=
  let kind := match ps.st with
    | .T _ _ _ _ => "T"
    | .T2 _ _ _ _ _ => "T2"
    | .EO _ none _ => "EO"
    | .EO _ (some _) _ => "EOZ"
  s!"{kind} window {(far ps.st).length} near {(nearN ps.st).length} unpacked frozen {(sOf ps.st).length} m {ps.m} k {ps.k}"

end H58953
