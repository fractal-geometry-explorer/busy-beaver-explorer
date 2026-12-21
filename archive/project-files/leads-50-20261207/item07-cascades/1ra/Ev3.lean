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
end H65140
open H65140 in
def main (args : List String) : IO Unit := do
  let B0 := args[0]!.toNat!; let B1 := args[1]!.toNat!; let N := args[2]!.toNat!
  if B0 == 0 then tr start 0 N; return
  for B in List.range (B1 + 1) do
    if B ≥ B0 then
      for v in List.range (2 ^ B) do
        if v ≥ 1 then
          let (a, G) := ofv v
          go3 s!"{B},1,{v}" ⟨[2 * B + 2], a, G⟩ 0 N
          go3 s!"{B},x1,{v}" ⟨[1, 2 * B], a, G⟩ 0 N
