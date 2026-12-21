import XRace
namespace H65140
def wn : List Nat → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: V => 2 ^ ((x + 1) / 2) * wn (y :: V) + 2 ^ ((x - 1) / 2)
def bw : List Nat → Nat
  | [] => 0
  | [x] => (x - 2) / 2
  | x :: y :: V => (x + 1) / 2 + bw (y :: V)
def psum : List Nat → Nat
  | [] => 0
  | g :: G => (g + 1) / 3 + psum G
def lowv : Nat → List Nat → Nat
  | a, [] => 2 ^ (a - 1)
  | a, g :: G => if g % 3 = 2 then 2 ^ (a - 1) + lowv (a + (g + 1) / 3) G else 2 ^ (a - 1)
def knext : Nat → List Nat → Nat
  | a, [] => a
  | a, g :: G => if g % 3 = 2 then knext (a + (g + 1) / 3) G else a + g / 3
def mres : List Nat → Option Nat
  | [] => none
  | g :: G => if g % 3 = 2 then mres G else some (g % 3)
def info (c : AC) : String :=
  let m := match mres c.G with | none => "-" | some r => toString r
  s!"{m} w={wn c.W} B={bw c.W} v={lowv c.a c.G} K={c.a + psum c.G} kn={knext c.a c.G} a={c.a} Wh={c.W.take 4} len={c.W.length} G={c.G.take 6}"
def kind (c : AC) : String :=
  match astep c with
  | some _ => match c.W with
    | [_] => "AN1" | [1, _] => "AN2"
    | _ => if 2 ≤ c.a then "reg" else match lead2 c.G with
      | (_, []) => "reg" | (_, h :: _) => if 3 ≤ h then "reg" else s!"COLL{h}"
  | none => match c.W with
    | 1 :: _ :: [] => "XANU"
    | x :: _ => if x % 2 = 0 then "INNER" else match lead2 c.G with
      | (_, h :: _) => s!"XCOLL{h}" | _ => "?"
    | _ => "?"
partial def go (c : AC) (n N : Nat) : IO Unit := do
  if n ≥ N then return
  let k := kind c
  match bstep c with
  | none => IO.println s!"FAIL at {n}: {info c}"
  | some c' =>
    if k != "reg" then IO.println s!"{n} {k}: {info c}  ->  {info c'}"
    go c' (n+1) N
-- the aligned counter with value v (bits at the low part and the gaps)
def bitsOf (v : Nat) : List Nat := (List.range (Nat.log2 v + 1)).filter (fun i => v.testBit i)
def ofv (v : Nat) : Nat × List Nat :=
  match bitsOf v with
  | [] => (1, [])
  | b :: bs => (b + 1, (List.zip (b :: bs) bs).map (fun (x, y) => 3 * (y - x) - 1))
def csv (c : AC) : String :=
  let m := match mres c.G with | none => "n" | some r => toString r
  s!"{m},{wn c.W},{bw c.W},{lowv c.a c.G},{c.a + psum c.G},{knext c.a c.G},{c.a},{c.W.head!},{c.W.length},{c.G.length}"
partial def go2 (tag : String) (c : AC) (n N : Nat) : IO Unit := do
  if n ≥ N then return
  let k := kind c
  match bstep c with
  | none => IO.println s!"{tag};FAIL;{csv c}"
  | some c' =>
    if k != "reg" then IO.println s!"{tag};{k};{csv c};{csv c'}"
    go2 tag c' (n+1) N

def mis (G : List Nat) : List (Nat × Nat) :=
  -- (index, gap) of misaligned gaps with bit position
  let rec go : Nat → List Nat → List (Nat × Nat)
    | _, [] => []
    | k, g :: G => (if g % 3 = 2 then [] else [(k, g)]) ++ go (k + (g + 1) / 3) G
  go 0 G
def info2 (c : AC) : String :=
  s!"w={wn c.W} B={bw c.W} v={lowv c.a c.G} K={c.a + psum c.G} kn={knext c.a c.G} a={c.a} W={c.W.take 5}/{c.W.length} mis={mis c.G |>.map (fun (k,g) => (k + c.a, g))} nmis={nmis c.G}"
partial def tr (c : AC) (n N : Nat) : IO Unit := do
  if n ≥ N then return
  let k := kind c
  match bstep c with
  | none => IO.println s!"FAIL at {n}: {info2 c}"
  | some c' =>
    if k != "reg" then IO.println s!"{n} {k}: {info2 c}"
    tr c' (n+1) N

-- value bits of the counter: list of bit positions (from 0) that are set, plus misaligned gap marks
def cinfo (c : AC) : String :=
  let ms := mis c.G |>.map (fun (k,g) => s!"{k + c.a}:{g % 3}:{g}")
  s!"{wn c.W},{bw c.W},{lowv c.a c.G},{c.a + psum c.G},{knext c.a c.G},{c.a},{nmis c.G},{String.intercalate "|" ms}"
partial def go3 (tag : String) (c : AC) (n N : Nat) : IO Unit := do
  if n ≥ N then IO.println s!"{tag};END;{cinfo c}"; return
  if lostB c then IO.println s!"{tag};LOST;{cinfo c}"; return
  let k := kind c
  match bstep c with
  | none => IO.println s!"{tag};FAIL;{cinfo c}"
  | some c' =>
    if k != "reg" then IO.println s!"{tag};{k};{cinfo c};{cinfo c'}"
    go3 tag c' (n+1) N

def goodWB : List Nat → Bool
  | [] => false
  | [x] => x % 2 == 0 && 2 ≤ x
  | b :: x :: W => b % 2 == 1 && goodWB (x :: W)
def goodHB : List Nat → Bool
  | [] => false
  | [x] => x % 2 == 0 && 2 ≤ x
  | x :: y :: V => 1 ≤ x && goodWB (y :: V)
def misA (a : Nat) (G : List Nat) : List (Nat × Nat) := (mis G).map (fun (k, g) => (k + a, g))
def eff (p : Nat × Nat) : Nat := p.1 + p.2 / 3
def J2s (c : AC) : String :=
  let w := wn c.W; let B := bw c.W; let v := lowv c.a c.G; let K := c.a + psum c.G
  let base := if goodHB c.W && 1 ≤ c.a && nmis c.G ≤ 2 then "" else "base "
  let U := w + 2 * v ≤ 2 ^ (B + 1) + 1
  let pat := match misA c.a c.G with
    | [] => if w + 2 * v ≤ 2 ^ (B + 1) + 2 ^ B + 1 && (w % 2 == 1 || U) then "" else "U3 "
    | [p] => if !U then "U " else if p.2 % 3 == 1 then (if K ≤ B then "" else "K1 ") else (if K ≤ B + 1 then "" else "K0 ")
    | [p, q] =>
      if !U then "U "
      else if q.2 % 3 != 1 then "r2 "
      else if !(K ≤ B) then "K2 "
      else if p.2 % 3 == 1 then
        (if 2 ^ (eff q + 2) + 1 ≤ w + 2 * v + 2 ^ (eff p + 1) then "" else "f11 ")
      else
        (if 2 ^ (eff p + 1) + 1 ≤ w + 2 * v then "" else "f01 ") ++ (if eff p + 2 ≤ eff q → 2 ^ (eff q + 1) + 1 ≤ w + 2 * v then "" else "f01b ")
    | _ => "n3 "
  let evc := match c.W with
    | x :: _ :: _ => if x % 2 == 0 then (if nmis c.G == 0 && K + 2 ≤ B && 2 ^ (K + 1) + 1 ≤ w then "" else "EV ") else ""
    | _ => ""
  base ++ pat ++ evc
def isX (c : AC) : Bool := ((ended c.W || (oneW c.W && c.a == 1)) && nmis c.G == 1 && nz c.G == 1) ||
  (match c.W with | [_] => nmis c.G == 1 && mres c.G == some 1 && knext c.a c.G == bw c.W && c.a + 1 != bw c.W | _ => false)
def fam (c : AC) : String :=
  match astep c with
  | some _ => match c.W with
    | [_] => "AN1" | [1, _] => "AN2"
    | _ => if 2 ≤ c.a then "reg" else match lead2 c.G with
      | (_, []) => "reg" | (_, h :: _) => if 3 ≤ h then "reg" else s!"COLL{h}"
  | none => match c.W with
    | x :: y :: V =>
      if x = 1 ∧ V = [] then "XANU"
      else if x % 2 = 0 then "INNER"
      else match lead2 c.G with
        | (t, h :: G0) =>
          match zs (rl G0) with
          | some _ => "XZ"
          | none => if h = 0 then s!"xg{t % 2}0" else match wv (phi (phi (x :: y :: V))) with
            | some (k, _, _) => s!"xg{t % 2}1{k}"
            | none => "xw?"
        | _ => "?"
    | _ => "?"
def nums (c : AC) : String :=
  let ms := misA c.a c.G
  let e := ms.map eff
  s!"{wn c.W},{bw c.W},{lowv c.a c.G},{c.a + psum c.G},{c.a},{ms.map (fun p => p.2 % 3)},{e}"
partial def go8 (tag : String) (c : AC) (n N : Nat) : IO Unit := do
  if n ≥ N then return
  if isX c then return
  let k := fam c
  match bstep c with
  | none => return
  | some c' =>
    if k != "reg" then IO.println s!"{tag};{k};{nums c};{nums c'}"
    go8 tag c' (n+1) N
partial def go5 (tag : String) (c : AC) (n N : Nat) (chk : Bool) : IO Unit := do
  if n ≥ N then IO.println s!"{tag};END"; return
  let k := kind c
  if chk || k != "reg" then
    if isX c then IO.println s!"{tag};X;{cinfo c}"; return
    let j := J2s c
    if j != "" then IO.println s!"{tag};JFAIL {j};{cinfo c}"; return
    if lostB c then IO.println s!"{tag};LOST;{cinfo c}"; return
  match bstep c with
  | none => IO.println s!"{tag};FAIL;{cinfo c}"
  | some c' =>
    if k != "reg" then
      let j' := J2s c'
      if j' != "" ∧ ¬ isX c' then IO.println s!"{tag};BREAK {j'};{k};{cinfo c};{cinfo c'}"; return
    go5 tag c' (n+1) N (k != "reg")
end H65140
open H65140 in
def main (args : List String) : IO Unit := do
  let B0 := args[0]!.toNat!; let B1 := args[1]!.toNat!; let N := args[2]!.toNat!
  if B0 == 0 then go5 "orb" start 0 N true; return
  let md := args.getD 3 ""
  for B in List.range (B1 + 1) do
    if B ≥ B0 then
      for v in List.range (2 ^ B) do
        if v ≥ 1 then
          let (a, G) := ofv v
          if md == "f" then
            go8 s!"{B},1,{v}" ⟨[2 * B + 2], a, G⟩ 0 N
            go8 s!"{B},x1,{v}" ⟨[1, 2 * B], a, G⟩ 0 N
          else if md == "j" then
            go5 s!"{B},1,{v}" ⟨[2 * B + 2], a, G⟩ 0 N true
            go5 s!"{B},x1,{v}" ⟨[1, 2 * B], a, G⟩ 0 N true
          else
            go3 s!"{B},1,{v}" ⟨[2 * B + 2], a, G⟩ 0 N
            go3 s!"{B},x1,{v}" ⟨[1, 2 * B], a, G⟩ 0 N
