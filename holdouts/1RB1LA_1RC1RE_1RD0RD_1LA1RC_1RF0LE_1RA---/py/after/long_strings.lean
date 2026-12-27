import Erased
import Grown

/-!
Certificates for strings in front of a long run (`TenC`, `OneC` in lean/LongString.lean).  Needs the .olean files of `lean/check.sh` in LEAN_PATH.

    ./whole_row items.txt 5 2 fronts | grep ^1 > fronts.txt
    lean --run long_strings.lean fronts.txt > certs.txt      -- about 3 minutes; input of long_strings.py

One line for each string: kind of the run, gaps, first gap, does the certificate prove that the run lasts (`long`), digits in front of the cycle, packets, words and new digits of a cycle,
words used before it, the certificate.  Without a certificate: null and the reason.  "exit left in state E" means that the first packet at the run erases it.

    lean --run long_strings.lean erased kinds.txt > ecerts.txt      -- for erased_runs.py, which writes kinds.txt and reads ecerts.txt

    lean --run long_strings.lean grown kinds.txt > gcerts.txt       -- the same, for `GrowC` of lean/Grown.lean

One line for each gap where the first packet erases the run: gap, one or two runs erased, does a certificate for the next run exist, `ErC` of lean/Erased.lean, and for the next run its `OneC`.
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
/-- The first cells of T, as many as the head needs to turn there. -/
def startAt (T : List Bool) : Option (List Bool × List Bool) :=
  (List.range (min T.length 400)).findSome? fun k =>
    let G := T.take (k + 1)
    (runG .D 0 [] (G.drop 1) (G.head! :: Fz 20) .E).bind fun l => (splitPre tailD l).map fun X => (G, X)

/-- The words that the end of the packet asks for. -/
def asks (r : List Bool) : Nat → List Bool → Option (List Nat × Nat)
  | 0, _ => none
  | f + 1, l => match seg .D l r .D 9 0 with
    | some (k, none) => some ([], k)
    | some (k, some r1) => (asks r1 f []).map fun p => (k :: p.1, p.2)
    | none => none

def meetOf (R : List Bool) (z : Nat) : Option Meet :=
  (asks (Fz (4 + z) ++ R) 60 tailD).bind fun (as, b) => (runG .D b as tailD (Fz (4 + z) ++ R) .D).map fun F => ⟨as, b, F⟩

/-- F in front of the run, T behind it. -/
partial def findErase (F T : List Bool) (lim : Nat) : Except String ErC := Id.run do
  let x0 := peels 9 (F ++ Os 8)
  let mut ops := x0.1.toArray
  let mut S := x0.2
  for _ in List.range lim do
    match stepQ S with
    | some (o, S') => ops := ops ++ o.toArray; S := S'
    | none =>
      let some S0 := splitPre uL S | return .error "no u"
      let some (.exL _ R .E) := lrun trans 20000 0 S0 pk .E | return .error "the run is not erased"
      let some (G, X) := startAt T | return .error "the head does not turn behind the run"
      let (some v0, some v1) := (meetOf R 3, meetOf R 1) | return .error "no end"
      let C : ErC := ⟨F, ops.toList, S0, R, G.head!, G.drop 1, X, v0, v1⟩
      return if C.ok then .ok C else .error "wrong certificate"
  return .error "limit"

def jm (v : Meet) : String := s!"[{v.as},{v.b},{jb v.F}]"
def je (C : ErC) : String := s!"[{jb C.F},{js jop C.p},{jb C.S},{jb C.R},{jb (C.c :: C.G)},{jb C.X},{jm C.v0},{jm C.v1}]"
def jo (C : OneC) : String := s!"[{jb C.F},{js jop C.p},{C.e},{jb C.S},{jb C.R},{C.b},{jt C.T}]"

/-- A line of kinds.txt: gap, string before the run, cells behind it, does a long run follow these; the last two again for the cells behind the second run. -/
def erased (file : String) : IO Unit := do
  let b := fun (s : String) => s.toList.map (· == '1')
  for l in (← IO.FS.lines file) do
    let w := l.splitOn " "
    let two := b w[2]! == sepT
    let T := if two then b w[4]! else b w[2]!
    match findErase (b w[1]!) T 150 with
    | .error e => IO.println s!"[{w[0]!},null] {e}"
    | .ok C =>
      -- with all the cells up to the next run
      let X := C.X ++ T.drop (C.G.length + 1)
      let next := if !two && w[3]! == "1" then findOne X 150 else .error "not looked for"
      match next with
      | .ok N => if N.long then IO.println s!"[{w[0]!},{if two then 2 else 1},true,{je { C with G := T.drop 1, X := X }},{jo N}]" else IO.println s!"[{w[0]!},1,false,{je C}]"
      | .error _ => IO.println s!"[{w[0]!},{if two then 2 else 1},false,{je C}]"
    (← IO.getStdout).flush

/-- `startP` (StockLife.lean) with more ways to cross the stock, as in pieces.lean. -/
def startW : Nat → List Bool → List LOp
  | 0, _ => []
  | n + 1, S => if S = BL 0 ∨ S = botB then [] else
    match (quietOf S).orElse fun _ => (List.range 7).findSome? fun a => farOf a S with
    | some (o, D) => o :: startW n D
    | none => []

/-- The program that takes X to its first level, the words of this level, its marker, and the string behind it. -/
partial def toLevel (X : List Bool) (lim : Nat) : Option (List Op × Nat × Mark × List Bool) := Id.run do
  let mut S := X
  let mut ops : Array Op := #[]
  for _ in List.range lim do
    let mut go := true
    while go do
      match peel S with
      | some (.lev k M, S') => return some (ops.toList, k, M, S')
      | some (o, S') => ops := ops.push o; S := S'
      | none => go := false
    match exec [.go [] 0] S with
    | some S' => ops := ops.push (.go [] 0); S := S'
    | none => return none
  return none

def turnOf (I R : List Bool) (z : Nat) : Option Turn :=
  (asks (Fz (4 + z) ++ R) 60 (tailD ++ I)).bind fun (as, b) => (runG .D b as (tailD ++ I) (Fz (4 + z) ++ R) .D).bind fun F =>
    match planOf 3000 F with
    | ⟨p, .turn at' s D j C⟩ => some ⟨as, b, F, p, at', s, D, j, C⟩
    | _ => none

def jl : LOp → String
  | .run p a D b => s!"[\"r\",{js jop p},{a},{jb D},{b}]"
  | .far a Y ks D => s!"[\"f\",{a},{jb Y},{ks},{jb D}]"
def jv (v : Turn) : String := s!"[{v.as},{v.b},{jb v.F},{js jop v.prog},{v.at'},{jb v.s},{jb v.D},{v.j},{jb v.C},{js jl (startW 500 v.C)}]"

/-- For each gap of kinds.txt where the first packet erases one run: does the string behind it make a level that later packets turn into a stock. -/
def grown (file : String) : IO Unit := do
  let b := fun (s : String) => s.toList.map (· == '1')
  for l in (← IO.FS.lines file) do
    let w := l.splitOn " "
    let T := b w[2]!
    if T == sepT then continue
    match findErase (b w[1]!) T 150 with
    | .error _ => pure ()
    | .ok E =>
      match toLevel (E.X ++ T.drop (E.G.length + 1)) 400 with
      | none => IO.println s!"[{w[0]!},null] no level"
      | some (q, k, M, S1) =>
        match turnOf (front q) E.R 3, turnOf (front q) E.R 1 with
        | some v0, some v1 =>
          -- most cells behind the first level belong to the tape behind; some are read
          let C? := (List.range (min 300 (S1.length + 1))).findSome? fun e =>
            let T' := T.take (T.length - S1.length + e)
            let C : GrowC := ⟨E.F, E.p, E.S, E.R, E.c, T'.drop 1, E.X ++ T'.drop (E.G.length + 1), q, k, M, S1.take e, v0, v1⟩
            if C.ok then some C else none
          match C? with
          | none => IO.println s!"[{w[0]!},null] wrong certificate"
          | some C =>
            if !(slowP (startW 500 v0.C) v0.C && slowP (startW 500 v1.C) v1.C) then IO.println s!"[{w[0]!},null] no slow rounds"
            else
              let N := if w[3]! == "1" then findOne S1 150 else .error ""
              let jn := match N with | .ok N => if nextOk C N then jo N else "0" | .error _ => "0"
              IO.println s!"[{w[0]!},{jb C.F},{js jop C.p},{jb C.S},{jb C.R},{jb (C.c :: C.G)},{jb C.X},{js jop q},{k},[{jb M.m0},{jb M.m1},{jb M.m2},{jb M.m3}],{jb C.S1},{jv v0},{jv v1},{jn}]"
        | _, _ => IO.println s!"[{w[0]!},null] no stock"
    (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  if args[0]! == "grown" then return ← grown args[1]!
  if args[0]! == "erased" then return ← erased args[1]!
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
