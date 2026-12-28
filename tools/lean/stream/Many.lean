import TM.Stream

/-! The program of `TM/Stream.lean` started from given tapes (`many.sh`): does the machine halt, and after how many steps?  It is the
loop of the program without its proof, so what it reports are not theorems. -/

open TM TM.Stream

def tab (m : String) : Table :=
  let cs := m.toList.toArray
  let a := (Array.range 12).map fun i =>
    let j := (i / 2) * 7 + (i % 2) * 3
    if cs[j]! == '-' then none else some (cs[j]! == '1', if cs[j+1]! == 'R' then Dir.R else Dir.L, cs[j+2]!.toNat - 65)
  fun q b => a.getD (2 * q + (if b then 1 else 0)) none

instance : Inhabited (Conf × Nat × String × Nat) := ⟨⟨true, [], [], 0, 1⟩, 0, "", 0⟩

/-- As `TM.Stream.loop`, from any configuration: where it ends, the steps, why, and the turns left. -/
partial def go (δ : Table) (T fuel : Nat) (c : Conf) (n : Nat) (H : Str) (σ : S δ) : Conf × Nat × String × Nat :=
  if n ≥ T then (c, n, "alive", fuel) else if fuel = 0 then (c, n, "undecided", 0) else
  let (x, σ) := tryCyc c (cands H c σ) σ
  let (c₁, H, n) : Conf × Str × Nat := match x with
    | none => (c, H, n)
    | some (r, l, m) =>
      let t := (l.flatMap fun x => [(x.1, x.2.1), (x.2.1, x.2.2)]).reverse
      (r.c', if m < 24 then ((List.replicate m t).flatten ++ H).take 400 else t, n + r.n)
  match single c₁ σ with
  | (none, _) => (c₁, n, "stop", fuel)
  | (some (r, t), σ) =>
    let H := match t with
      | none => []
      | some t => (c₁.q, t) :: (if H.length > 400 then H.take 100 else H)
    go δ T (fuel - 1) r.c' (n + r.n) H σ

/-- Cell by cell: does the last crossing halt? -/
def last (δ : Table) : Nat → List Bool → List Bool → Nat → String
  | 0, _, _, _ => "undecided"
  | k + 1, l, r, q =>
    match δ q (r.headD false) with
    | none => "HALT"
    | some (w, .R, q') => last δ k (w :: l) r.tail q'
    | some (w, .L, q') => last δ k l.tail (l.headD false :: w :: r.tail) q'

def chunk (w : Nat) (l : List Bool) : Nat → List Blk
  | 0 => []
  | k + 1 => if l.isEmpty then [] else
    let x := l.take w
    (x ++ List.replicate (w - x.length) false, 0) :: chunk w (l.drop w) k

partial def lines (h : IO.FS.Stream) (f : String → IO Unit) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return ()
  f l
  lines h f

def main (a : List String) : IO Unit := do
  let δ := tab a[0]!
  let w := a[1]!.toNat!
  let K := a[2]!.toNat!
  let fuel := a[4]!.toNat!
  lines (← IO.getStdin) fun s => do
    -- the state is the letter before the head's cell; without one the head is on the first cell in state A
    let bits (l : List Char) := (l.filter fun c => c == '0' || c == '1').map (· == '1')
    let (l, r) := s.toList.span fun c => !('A' ≤ c && c ≤ 'F')
    let (l, q, t) := if r.isEmpty then ([], 0, bits l) else ((bits l).reverse, r.head!.toNat - 65, bits r.tail)
    let (c, n, r, f) := go δ (2 ^ a[3]!.toNat!) fuel ⟨true, chunk w t t.length, chunk w l l.length, q, 1⟩ 0 [] { w := w, mask := (8 ^ K - 1).toUInt64, hub := {} }
    let U := c.U.flatMap (·.1)
    let V := c.V.flatMap (·.1)
    let r := if r != "stop" then r else
      if c.d then last δ 100000000 V U c.q else last δ 100000000 (U.drop 1) (U.headD false :: V) c.q
    IO.println s!"{r} 2^{n.log2} cells {U.length + V.length} turns {fuel - f}"
    (← IO.getStdout).flush
