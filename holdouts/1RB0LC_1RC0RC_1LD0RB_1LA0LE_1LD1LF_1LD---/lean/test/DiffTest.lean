import Run

/-!
Differential test: Lean's `astep`, `ff`/`ffOK` and `evstep` against `py/abs/absm.py` and `counter.fast_forward`.
Reads `cases.tok` from the working directory; `py/abs/difftest.py` writes it and runs this file.
A line is `S items | a b items' | a' b'` (a sweep), `E` the same for a whole event, or `F digits | K digits' |` (digits least significant first).
-/

open H83065

partial def parseItems : List String → List It → Option (List It × List String)
  | "|" :: r, acc => some (acc.reverse, r)
  | "D" :: k :: u :: v :: r, acc => parseItems r (It.d (k == "1") u.toNat! v.toNat! :: acc)
  | "M" :: r, acc => parseItems r (It.M :: acc)
  | "Y" :: n :: r, acc => parseItems r (It.Y n.toNat! :: acc)
  | "I" :: r, acc => parseItems r (It.I :: acc)
  | _, _ => none

def toDig : It → Option Dig
  | .d k u v => some (k, u, v)
  | _ => none

def runTests : IO Unit := do
  let s ← IO.FS.readFile "cases.tok"
  let mut bad := 0
  let mut ns := 0
  let mut nf := 0
  let mut ne := 0
  for line in s.splitOn "\n" do
    let toks := (line.splitOn " ").filter (· ≠ "")
    match toks with
    | "S" :: t =>
      ns := ns + 1
      let ok := match parseItems t [] with
        | some (i1, a :: b :: r) =>
          match parseItems r [] with
          | some (i2, [a2, b2]) => astep i1 a.toNat! b.toNat! == some (i2, a2.toNat!, b2.toNat!)
          | _ => false
        | _ => false
      if !ok then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"step mismatch: {line.take 200}"
    | "E" :: t =>
      ne := ne + 1
      let ok := match parseItems t [] with
        | some (i1, a :: b :: r) =>
          match parseItems r [] with
          | some (i2, [a2, b2]) => evstep i1 a.toNat! b.toNat! == some (i2, a2.toNat!, b2.toNat!)
          | _ => false
        | _ => false
      if !ok then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"event mismatch: {line.take 200}"
    | "F" :: t =>
      nf := nf + 1
      let ok := match parseItems t [] with
        | some (i1, k :: r) =>
          match parseItems r [], i1.mapM toDig with
          | some (i2, []), some ds =>
            let K := k.toNat!
            i2.mapM toDig == some (ff ds K) && ffOK ds K && !ffOK ds (K + 1)
          | _, _ => false
        | _ => false
      if !ok then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"fast_forward mismatch: {line.take 200}"
    | _ => pure ()
  IO.println s!"{ns} step cases, {nf} fast_forward cases, {ne} event cases, {bad} mismatches"

#eval runTests
