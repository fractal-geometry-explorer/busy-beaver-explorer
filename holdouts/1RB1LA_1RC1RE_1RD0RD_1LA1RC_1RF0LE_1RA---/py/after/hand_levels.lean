import GrownLevels

/-!
Certificates for the levels of lean/GrownLevels.lean.  Needs the .olean files of `lean/check.sh` in LEAN_PATH.

    python3 erased_runs.py seeds plans.txt all.txt mcerts.txt fcerts.txt > seeds.txt
    lean --run hand_levels.lean seeds.txt 0 4 > nodes0.txt        -- the parts 0 to 3 of 4 can run at the same time, about 2 minutes
    python3 gap_tape.py > gap_tape.txt ; lean --run hand_levels.lean tape gap_tape.txt 11 > cells.txt        -- the counter at a gap of the real run (GrownRowCells.lean)
    lean --run hand_levels.lean tape erased.txt 11 > cells.txt        -- the same at the gap of GrownErasedCells.lean

One line for each level that a line of seeds.txt leads to (1 in front of a stock, 0 in front of a digit; the marker; the string behind the level): `Node` without the weights.
-/

namespace H60438
open TM TM.MR
def js {α : Type} (f : α → String) (l : List α) : String := "[" ++ ",".intercalate (l.map f) ++ "]"
def jb (l : List Bool) : String := "\"" ++ String.ofList (l.map fun b => if b then '1' else '0') ++ "\""
def jop : Op → String
  | .go as b => s!"[\"g\",{as},{b}]"
  | .lev k M => s!"[\"l\",{k},{jb M.m0},{jb M.m1},{jb M.m2},{jb M.m3}]"
  | .ink k I => s!"[\"i\",{k},{jb I}]"
def jl : LOp → String
  | .run p a D b => s!"[\"r\",{js jop p},{a},{jb D},{b}]"
  | .far a Y ks D => s!"[\"f\",{a},{jb Y},{ks},{jb D}]"
/-- A certificate for the third kind at the string S, if there is one. -/
def thirdOf (S : List Bool) : Option (Third × Nat) :=
  let (j, T) := lead S.length S
  if j < 2 then none else (exec [.go [] 0, .go [] 0, .go [] 0] ((U 2 ++ T) ++ Wn 14)).bind fun S1 => (splitPre uL (S1.take (S1.length - 13 * 8))).bind fun D =>
    match lrun trans 20000 0 D pk .E with
    | some (.exL _ r .A) => (splitPre cA r).bind fun Y => let K : Third := ⟨T, D, Y⟩; if K.ok then some (K, j - 2) else none
    | _ => none

/-- How the stock right of the string C is used: C is followed until one of the four kinds is found. -/
def kindOf (C : List Bool)  : Option Kind := Id.run do
  let mut S := C
  let mut seen : Array (List Bool) := #[]
  let mut ops : Array LOp := #[]
  for _ in List.range 500 do
    if S = BL 0 ∨ S = botB then return some (.slow ops.toList)
    if let some (K, k) := thirdOf S then if K.from ops.toList C k then return some (.third K ops.toList k)
    if let some i := seen.toList.idxOf? S then
      let (l0, l) := (ops.toList.take i, ops.toList.drop i)
      if let (some (_, _, v, _), some (_, n, _, c)) := (lprog l0 C 200, lprog l S 200) then if fastP l0 l C S v (200 - n) c then return some (.fast l0 l S v (200 - n) c)
      return .none
    seen := seen.push S
    match (quietOf S).orElse fun _ => (List.range 7).findSome? fun a => farOf a S with
    | some (o, D) => ops := ops.push o; S := D
    | none => return .none
  return .none

def jkind (C : List Bool) : String := match kindOf C with
  | some (.slow l) => if slowP l C then s!"[1,{js jl l}]" else "[0]"
  | some (.third K l k) => s!"[3,{js jl l},{k},{jb K.T},{jb K.D},{jb K.Y}]"
  | some (.fast l0 l S v q c) => s!"[4,{js jl l0},{js jl l},{jb S},{v},{q},{c},{lcost l}]"
  | .none => "[0]"

/-- The words and packets that a window asks for, until the head leaves it to the right, or until the digit behind it is turned into a stock (what stands right of the head then). -/
def scr (qe : St) : Nat → List Bool → List Bool → St → Option (List Nat × (Nat ⊕ List Bool))
  | 0, _, _, _ => none
  | f + 1, S, r, q =>
    if S = [] ∧ q = .D ∧ (splitPre Z12 r).isSome then (splitPre Z12 r).map fun F => ([], .inr F) else
    match seg qe S r q 60 0 with
    | some (k, none) => some ([], .inl k)
    | some (k, some r1) => (scr qe f [] r1 .D).map fun p => (k :: p.1, p.2)
    | none => none

/-- The head comes back over j words in state C, perhaps after it has crossed the new stock. -/
def bkOf (F : List Bool) : Nat → Nat → Option (Back × List Bool)
  | 0, _ => none
  | f + 1, j => match lrun trans 20000 0 (Wn j) F .D with
    | some (.exR _ l .C) => (splitPre tl l).map fun l => (.go j, l)
    | some (.exL _ r .A) => ((splitPre cA r).bind fun Y => (List.range 13).findSome? fun k => match lrun trans 20000 0 (Wr k) Y .C with
      | some (.exR _ l .C) => (splitPre tl l).map fun l => (Back.turn j Y k, l.dropLast)
      | _ => none).orElse fun _ => bkOf F f (j + 1)
    | _ => bkOf F f (j + 1)

/-- S without the shortest string at its start that hands every packet on. -/
def passOf (S : List Bool) : Option (List Bool × List Bool) := (List.range (min 200 (S.length / 2))).findSome? fun n =>
  let r := S.drop (2 * n + 2)
  if (r = [] ∨ (splitPre uL r).isSome) ∧ (2 * n + 2 ≤ S.length) then if passX (S.take (2 * n + 2)) then some (S.take (2 * n + 2), r) else none else none

/-- Crossings of a string in front of a stock, until a string stands there that hands every packet on. -/
partial def crkOf (C : List Bool) (lim : Nat) : Option (List KOp × List Bool × List Bool) := if lim = 0 then none else
  match passOf C with
  | some (p, E) => some ([], p, E)
  | none => match (runG .C 0 [] (C ++ Wn 14) cA .A).bind (splitPre tl) with
    | some r => let y := stripW r; (crkOf y.2 (lim - 1)).map fun x => (.q 14 y.2 y.1 :: x.1, x.2)
    | none => ((List.range 7).findSome? fun a => match lrun trans 20000 0 (C ++ Wn a) cA .A with
        | some (.exL _ r .A) => (splitPre cA r).bind fun Y => (List.range 13).findSome? fun k => match lrun trans 20000 0 (Wr k) Y .C with
           | some (.exR _ l .C) => (splitPre tl l).map fun l => (a, Y, k, l.dropLast)
           | _ => none
        | _ => none).bind fun (a, Y, k, D) => (crkOf D (lim - 1)).map fun x => (.f a Y k D :: x.1, x.2)

/-- A crossing that leaves the string and the stock as they were. -/
def loopOf (C : List Bool) : Option KOp := [0, 1].findSome? fun a => match lrun trans 20000 0 (C ++ Wn a) cA .A with
  | some (.exL _ r .A) => (splitPre cA r).bind fun Y => let o := KOp.f a Y (1 - a) C; if crk [o] C 1000 == some (C, 1000, 1) then some o else none
  | _ => none

partial def closeOf (S : List Bool) (sp : List Op) (lim : Nat) : Option (List Op × Close2) := if lim = 0 then none else
  match passOf S with
  | some (p, E) => match planA 3000 E with
    | ⟨q, .calm⟩ => some (sp, .calm p E q)
    | ⟨q, .turn as s F j C⟩ => (kindOf C).map fun K => (sp, .turn p E q as s F j C K)
    | ⟨q, .more S1⟩ => (end2Of S1).bind fun P => (kindOf P.C).map fun K => (sp, .turn2 p E { P with prog := q } K)
  | none => match scr .C 60 S cA .A with
    | some (as, .inl b) => ((runG .C b as S cA .A).bind (splitPre tl)).bind fun S1 => closeOf S1 (sp ++ [.go as b]) (lim - 1)
    | some (as, .inr F) => (bkOf F 40 0).bind fun (b, C) => ((loopOf C).map fun o => (sp, Close2.loop S as F b C o)).orElse fun _ => (crkOf C 100).bind fun (ks, p, E) => (kindOf E).bind fun K => (crk ks C 1000).map fun x => (sp, .cross S as F b C ks x.2.1 x.2.2 p E K)
    | none => none

def cellOf (l : List Bool) : Option Cell := match scr .D 60 l Z12 .D with
  | some (as, .inl b) => (runS b as l Z12 .D).bind fun e => (closeOf e [] 400).map fun x => ⟨as, b, e, x.1, x.2⟩
  | _ => none

/-- A program up to its first level. -/
def upTo : List Op → Option (List Op × Nat × Mark)
  | [] => none
  | .lev k M :: _ => some ([], k, M)
  | o :: p => (upTo p).map fun x => (o :: x.1, x.2)

/-- The way from the string S in front of a stock to its first level, the words of this level, its marker, and the string behind it. -/
partial def wayOf (S : List Bool) (lim : Nat) : Option (List LOp × Nat × Mark × List Bool) := if lim = 0 then none else
  match (quietOf S).orElse fun _ => (List.range 7).findSome? fun a => farOf a S with
  | some (.run p a D b, D1) => (match upTo p with
    | some (p1, k, M) => (exec p1 (S ++ Wn a)).bind fun X => let y := stripW X; (splitPre (U k ++ M.m0) y.2).map fun S1 => ([.run p1 a y.2 y.1], k, M, S1)
    | none => (wayOf D1 (lim - 1)).map fun x => (.run p a D b :: x.1, x.2))
  | some (o, D1) => (wayOf D1 (lim - 1)).map fun x => (o :: x.1, x.2)
  | none => none

def startOp : Nat → List Bool → List LOp
  | 0, _ => []
  | n + 1, S => if S = BL 0 ∨ S = botB then [] else
    match (quietOf S).orElse fun _ => (List.range 7).findSome? fun a => farOf a S with
    | some (o, D) => o :: startOp n D
    | none => []

def left1000 (l : List LOp) (S : List Bool) : Nat := match lprog l S 1000 with | some x => x.2.1 | none => 0

/-- The weights are 0 here. -/
def nodeOf (K : Key) : Option Node := do
  let (A, l, way, k, K1) ← if K.b then do
      let (w, k, M, S1) ← wayOf K.S 300
      pure (⟨[], [], [], [], [], 0, [], []⟩, startOp 500 K.S, Path.stock w (left1000 w K.S), k, (⟨M, true, S1, 0⟩ : Key))
    else match planOf 3000 K.S with
      | ⟨q, .turn as s F j C⟩ => do
        let A : SlowC := ⟨K.S, q, as, s, F, j, C, startOp 500 C⟩
        match upTo q with
        | some (q1, k, M) => do
          let S1 ← (exec q1 K.S).bind (splitPre (U k ++ M.m0))
          pure (A, [], Path.dig q1, k, (⟨M, false, S1, 0⟩ : Key))
        | none => do
          let (w, k, M, S1) ← wayOf C 300
          pure (A, [], Path.turn q as s F j C w (left1000 w C), k, (⟨M, true, S1, 0⟩ : Key))
      | _ => none
  let c := fun m => cellOf (U 2 ++ (m ++ way.I))
  pure ⟨K, A, l, way, k, K1, ← c K.M.m0, ← c K.M.m1, ← c K.M.m2, ← c K.M.m3⟩

def jM (M : Mark) : String := s!"[{jb M.m0},{jb M.m1},{jb M.m2},{jb M.m3}]"
def jK (K : Key) : String := s!"[{jM K.M},{K.b},{jb K.S}]"
def jQ : KOp → String
  | .q a D b => s!"[\"q\",{a},{jb D},{b}]"
  | .f a Y k D => s!"[\"f\",{a},{jb Y},{k},{jb D}]"
def jBack : Back → String
  | .go j => s!"[{j}]"
  | .turn j Y k => s!"[{j},{jb Y},{k}]"
def jKind : Kind → String
  | .slow l => s!"[1,{js jl l}]"
  | .third K l k => s!"[3,{js jl l},{k},{jb K.T},{jb K.D},{jb K.Y}]"
  | .fast l0 l S v q c => s!"[4,{js jl l0},{js jl l},{jb S},{v},{q},{c}]"
def jEnd : Close2 → String
  | .calm p E q => s!"[\"calm\",{jb p},{jb E},{js jop q}]"
  | .turn p E q as s F j C K => s!"[\"turn\",{jb p},{jb E},{js jop q},{as},{jb s},{jb F},{j},{jb C},{jKind K}]"
  | .turn2 p E P K => s!"[\"turn2\",{jb p},{jb E},{js jop P.prog},{P.as},{jb P.s},{jb P.F},{P.j},{jb P.Y},{P.ks},{jb P.C},{jKind K}]"
  | .cross S as F b C ks n c p E K => s!"[\"cross\",{jb S},{as},{jb F},{jBack b},{jb C},{js jQ ks},{n},{c},{jb p},{jb E},{jKind K}]"
  | .loop S as F b C o => s!"[\"loop\",{jb S},{as},{jb F},{jBack b},{jb C},{jQ o}]"
def jCell (c : Cell) : String := s!"[{c.as},{c.b},{jb c.e},{js jop c.sp},{jEnd c.fin},{c.ex},{c.red}]"
def jA (A : SlowC) : String := s!"[{jb A.S},{js jop A.q},{A.as},{jb A.s},{jb A.F},{A.j},{jb A.C},{js jl A.l}]"
def jPath : Path → String
  | .dig q => s!"[\"dig\",{js jop q}]"
  | .turn q as s F j C l n => s!"[\"turn\",{js jop q},{as},{jb s},{jb F},{j},{jb C},{js jl l},{n}]"
  | .stock l n => s!"[\"stock\",{js jl l},{n}]"

/-- Everything but the weights is right.  -/
def Node.right (N : Node) : Bool :=
  let f := fun (c : Cell) => { c with } 
  let w := [N.c0, N.c1, N.c2, N.c3].foldl (fun a c => max a (c.ex + 138 - c.red)) 120
  ({ N with K := { N.K with w := w }, c0 := f N.c0 } : Node).ok

def main (file : String) (p n : Nat) : IO Unit := do
  let b := fun (s : String) => s.toList.map (· == '1')
  let mut todo : List Key := []
  for (l, i) in (← IO.FS.lines file).toList.zipIdx do
    if i % n == p then
      let w := l.splitOn " "
      todo := todo ++ [⟨⟨b w[1]!, b w[2]!, b w[3]!, b w[4]!⟩, w[0]! == "1", b w[5]!, 0⟩]
  let mut done : List Key := []
  while !todo.isEmpty do
    let some K := todo.head? | break
    todo := todo.tail
    if done.contains K then continue
    done := K :: done
    match nodeOf K with
    | none => IO.println s!"[{jK K},null]"
    | some N =>
      IO.println s!"[{jK K},{N.right},{jA N.A},{js jl N.l},{jPath N.way},{N.k},{jK N.K1},{jCell N.c0},{jCell N.c1},{jCell N.c2},{jCell N.c3}]"
      todo := todo ++ [N.K1]
    (← IO.getStdout).flush

/-- The marker that has a as one of its strings, and the digit. -/
def orbit (a : List Bool) : Option (Mark × Nat) :=
  let step (x : List Bool) := (runS 0 [] x pk .E).bind fun y => let (n, r) := lead 3 y; if n = 0 then none else some r
  let rec go : Nat → List Bool → Nat → Option (List Bool × Nat)
    | 0, _, _ => none
    | f + 1, x, k => match step x with | some y => go f y (k + 1) | none => some (x, k)
  (go 5 a 0).bind fun (d3, k) => if k > 3 then none else
    (runS 0 [1] d3 pk .E).bind fun y => (splitPre (U 2) y).bind fun m0 => (markOf m0).bind fun M => if M.dig (3 - k) == a then some (M, 3 - k) else none

/-- Inert strings, each with the words in front of it. -/
partial def inksOf (s : List Bool) : Option (List (List Bool × Nat)) := if s = [] then some [] else
  let (n, r) := lead s.length s
  if n = 0 then none else (cut (fun I => if inkOk I then some I else none) [] r).bind fun (I, r') => (inksOf r').map ((I, n) :: ·)

/-- The packets that go through before the string asks the tape behind it. -/
def quietPart (S : List Bool) : List Op := (planOf 3000 S).prog.takeWhile quiet

/-- `q`: a string in front of a digit, `SlowC`. -/
def slowOf (S : List Bool) : Option String := match planOf 3000 S with
  | ⟨q, .turn as s F j C⟩ => let A : SlowC := ⟨S, q, as, s, F, j, C, startOp 500 C⟩; if A.ok then some s!"[\"q\",{jA A}]" else none
  | _ => none

/-- The lines of `gap_tape.txt`: a digit with its marker and the inert strings behind it, the stock, and the string in front of the stock.  The first `lim` digits of a row get their cells.
A string that is neither a digit nor a string with a stock gets its program (`s`).  `q`: see above. -/
def tapeMain (file : String) (lim : Nat) : IO Unit := do
  for (l, i) in (← IO.FS.lines file).toList.zipIdx do
    let w := l.splitOn " "
    if w[0]! == "q" then IO.println ((slowOf (w[1]!.toList.map (· == '1'))).getD "null") else
    if w[0]! == "g" then IO.println s!"[\"g\",{w[1]!},\"{w[2]!}\",\"{w[3]!}\"]" else
    let s := w[2]!.toList.map (· == '1')
    if w[0]! == "w" then IO.println s!"[\"w\",{w[1]!},{jb s}]" else
    match ((List.range s.length).map (· + 1)).findSome? fun k => (orbit (s.take k)).bind fun (M, d) => (inksOf (s.drop k)).map fun l => (M, d, l) with
    | some (M, d, l) =>
      let c := if i < lim then (List.range 4).mapM fun e => cellOf (U 2 ++ (M.dig e ++ s.drop (M.dig d).length)) else some []
      IO.println s!"[\"u\",{w[1]!},{d},{jM M},{js (fun (x : List Bool × Nat) => s!"[{jb x.1},{x.2}]") l},{(c.map (js jCell)).getD "null"}]"
    | none => match kindOf (U w[1]!.toNat! ++ s) with
      | some (.slow l) => IO.println s!"[\"c\",{w[1]!},{jb s},{js jl l}]"
      | _ => IO.println s!"[\"s\",{w[1]!},{jb s},{js jop (quietPart (U w[1]!.toNat! ++ s))}]"
end H60438
def main (a : List String) : IO Unit := if a[0]! == "tape" then H60438.tapeMain a[1]! a[2]!.toNat! else H60438.main a[0]! a[1]!.toNat! a[2]!.toNat!
