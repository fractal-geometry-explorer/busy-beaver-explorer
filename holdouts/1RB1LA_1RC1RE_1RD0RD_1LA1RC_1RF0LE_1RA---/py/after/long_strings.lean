import LongString

/-!
Certificates for strings in front of a long run (`TenC`, `OneC` in lean/LongString.lean).  Needs the .olean files of `lean/check.sh` in LEAN_PATH.

    ./whole_row items.txt 5 2 fronts | grep ^1 > fronts.txt
    lean --run long_strings.lean fronts.txt > certs.txt      -- about 3 minutes; input of long_strings.py

One line for each string: kind of the run, gaps, first gap, does the certificate prove that the run lasts (`long`), digits in front of the cycle, packets, words and new digits of a cycle,
words used before it, the certificate.  Without a certificate: null and the reason.  "exit left in state E" means that the first packet at the run erases it.
-/

namespace H60438
open TM TM.MR
def js {α : Type} (f : α → String) (l : List α) : String := "[" ++ ",".intercalate (l.map f) ++ "]"
def jb (l : List Bool) : String := "\"" ++ String.ofList (l.map fun b => if b then '1' else '0') ++ "\""
def jop : Op → String
  | .go as b => s!"[\"g\",{as},{b}]"
  | .lev k M => s!"[\"l\",{k},{jb M.m0},{jb M.m1},{jb M.m2},{jb M.m3}]"
  | .ink k I => s!"[\"i\",{k},{jb I}]"
def jt (C : TenC) : String := s!"[{jb C.F},{js jop C.p},{C.a},{jb C.A},{js jop C.q},{C.c}]"
/-- The number of words 10 at the end, and the string without them. -/
def stripFast (S : List Bool) : Nat × List Bool :=
  let rec go : List Bool → Nat → Nat × List Bool
    | false :: true :: r, k => go r (k+1)
    | r, k => (k, r.reverse)
  go S.reverse 0
/-- One packet, and then the digits and inert strings that it leaves in front. -/
def stepQ (S : List Bool) : Option (List Op × List Bool) :=
  (exec [.go [] 0] S).map fun S1 => let x := peels 9 S1; (.go [] 0 :: x.1, x.2)

/-- Follows F in front of (10)^N until a string comes back. -/
partial def findTen (F : List Bool) (N : Nat) (lim : Nat) : Except String TenC := Id.run do
  let mut hist : Array (List Bool × Nat × Nat) := #[]  -- A, words left, ops so far
  let mut ops : Array Op := #[]
  let mut S := F ++ tens N
  let x0 := peels 9 S
  ops := ops ++ x0.1.toArray; S := x0.2
  for _ in List.range lim do
    let (k, A) := stripFast S
    if k < 40 then return .error s!"no tens after {hist.size} packets: {jb (S.take 260)}"
    if let some h := hist.find? (fun h => h.1 == A && h.2.1 != k) then
      let p := (ops.toList).take h.2.2
      let q := (ops.toList).drop h.2.2
      for pd in [2, 6, 12, 20, 40, 80, 140] do
        let C : TenC := ⟨F, p, N - h.2.1 + pd, A ++ tens (pd + (h.2.1 - N)), q, h.2.1 - k⟩
        if C.ok then return .ok C
      return .error s!"period not closed {h.2.1-k}"
    hist := hist.push (A, k, ops.size)
    match stepQ S with
    | some (o, S') => ops := ops ++ o.toArray; S := S'
    | none => return .error s!"packet leaves after {hist.size}: {jb (S.take 200)}"
  return .error "limit"

/-- Follows F in front of a run of ones to the packet that reaches the run. -/
partial def findOne (F : List Bool) (lim : Nat) : Except String OneC := Id.run do
  let e := 8
  let mut S := F ++ Os e
  let mut ops : Array Op := #[]
  let x0 := peels 9 S
  ops := ops ++ x0.1.toArray; S := x0.2
  for _ in List.range lim do
    match stepQ S with
    | some (o, S') => ops := ops ++ o.toArray; S := S'
    | none =>
      match splitPre uL S with
      | none => return .error "no u"
      | some S0 =>
        match lrun trans 20000 0 S0 pk .E with
        | some (.exL _ R .A) =>
          for b in [4, 10] do
            match lrun trans 20000 0 (tens b) R .C with
            | some (.exR _ F2 .D) =>
              match findTen F2 700 150 with
              | .ok T => let C : OneC := ⟨F, ops.toList, e, S0, R, b, T⟩; if C.ok then return .ok C
              | .error e => return .error ("ten: " ++ e)
            | _ => pure ()
          return .error "no return"
        | some (.exL _ _ q) => return .error s!"exit left in state {repr q}"
        | _ => return .error "no exit"
  return .error "limit"
def main (args : List String) : IO Unit := do
  let L ← IO.FS.lines args[0]!
  for l in L do
    let w := l.splitOn " "
    let F := (w[1]!).toList.map (· == '1')
    if w[0]! == "10" then
      match findTen F 700 150 with
      | .ok C => IO.println s!"[\"10\",{w[2]!},{w[3]!},{C.long},{levs C.p},{cost C.q},{C.c},{levs C.q},{C.a},{jt C}]"
      | .error e => IO.println s!"[\"10\",{w[2]!},{w[3]!},null] {e}"
    else
      match findOne F 150 with
      | .ok C => IO.println s!"[\"1\",{w[2]!},{w[3]!},{C.long},{levs C.p + levs C.T.p},{cost C.T.q},{C.T.c},{levs C.T.q},{C.e/2+C.b+C.T.a},[{jb C.F},{js jop C.p},{C.e},{jb C.S},{jb C.R},{C.b},{jt C.T}]]"
      | .error e => IO.println s!"[\"1\",{w[2]!},{w[3]!},null] {e}"
    (← IO.getStdout).flush
end H60438
def main (a : List String) : IO Unit := H60438.main a
