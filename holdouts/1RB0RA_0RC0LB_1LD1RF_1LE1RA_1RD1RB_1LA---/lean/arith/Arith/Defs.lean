import Arith.Reading

/-! # The checked computation: definitions

A reader (`rd` for one block, `rdSegs` for many) that follows the counter through blocks known only by their approximate
sizes, and a producer (`pstep`) that follows the first blocks exactly and describes all blocks pushed on the way by segments.
Integers only, no Mathlib, so that it runs compiled. -/

namespace H97509

/-- working precision, margin and bounds for `log_φ 2` -/
structure Prec where
  P : Nat
  E : Nat
  two : Int × Int
  /-- may blocks between `v (l+3)` and `2 v (l+3)` be passed? -/
  up : Bool

section
variable (K : Prec)

def Prec.D : Int := 2 ^ K.P
def Prec.e : Int := 2 ^ (K.P - K.E)

/-- parity of `v m` -/
def pv (m : Nat) : Nat := if m % 3 = 0 then 0 else 1

/-- the counter `x = a + c` goes up until it fits its level: new level and parity -/
def ups (m p : Nat) (i : Int × Int) : Option (Nat × Nat) :=
  if i.2 + K.e ≤ m * K.D then some (m, p)
  else if m * K.D + K.e ≤ i.1 ∧ i.2 + K.e ≤ (m+2) * K.D then some (m+1, (p + pv m + 1) % 2)
  else if (m+2) * K.D + K.e ≤ i.1 ∧ i.2 + K.e ≤ (m+2) * K.D + K.two.1 then some (m+2, (p + pv (m+2)) % 2)
  else if (m+2) * K.D + K.two.2 + K.e ≤ i.1 ∧ i.2 + K.e ≤ (m+4) * K.D then some (m+3, (p + 1) % 2)
  else none

/-- the size is away from the exact ones and below the fatal ones -/
def fine (l : Nat) (i : Int × Int) : Bool :=
  i.2 + K.e ≤ (l+1) * K.D ∨ ((l+1) * K.D + K.e ≤ i.1 ∧ i.2 + K.e ≤ (l+3) * K.D) ∨
    (K.up = true ∧ (l+3) * K.D + K.e ≤ i.1 ∧ i.2 + K.e ≤ (l+3) * K.D + K.two.1)

/-- the block (parity `q`) is met at level `l` by a counter of parity `p`: level and parity after it -/
def zeros : Nat → Nat → Nat → Nat → Int × Int → Option (Nat × Nat)
  | 0, _, _, _, _ => none
  | n+1, l, p, q, i =>
    if p = pv l then some (l+1, (q+1) % 2)
    else if fine K l i then zeros n (l+1) 1 ((q+1) % 2) i else none

def rd (m p : Nat) (i : Int × Int) (q : Nat) (k : Int × Int) : Option (Nat × Nat) :=
  match ups K m p i with
  | none => none
  | some (l, p') => zeros K 3 l p' q k

/-- two readings -/
def rd2 (m p : Nat) (i : Int × Int) (q : Nat) (k k' : Int × Int) : Option (Nat × Nat) :=
  match rd K m p i q k with
  | none => none
  | some (l, p') => rd K l p' k q k'

end

/-! ### Logarithms to the base phi -/

/-- `2^n log_phi z` for `z * 2^Q` between `lo` and `hi`; `f` are bounds for `phi * 2^Q`.  Each squaring needs 2 bits less. -/
def lg : Nat → Nat → Nat × Nat → Nat → Nat → Option (Int × Int)
  | n, Q, f, lo, hi =>
    let r : Nat := if f.2 ≤ lo then 1 else 0
    let l := if f.2 ≤ lo then lo * 2^Q / f.2 else lo
    let h := if f.2 ≤ lo then hi * 2^Q / f.1 + 1 else hi
    match n with
    | 0 => if 2^Q ≤ l ∧ h ≤ 2 * 2^Q then some (r, r + 2) else none
    | n+1 => if Q < 2 then none else
      (lg n (Q-2) (f.1 / 4, f.2 / 4 + 1) (l * l / 2^(Q+2)) (h * h / 2^(Q+2) + 1)).map fun u => (2^(n+1) * r + u.1, 2^(n+1) * r + u.2)

/-! ### Segments -/

inductive Seg
  /-- one block, about `f * 2^e * B`, parity `q` -/
  | one (f e q : Nat)
  /-- `k` pairs of blocks, about `3 * 2^(e+3i) * B` and `2^(e+3i+2) * B`, all of parity `q` -/
  | climb (e k q : Nat)
  deriving Repr, DecidableEq

/-! ### The producer -/

structure PS where
  m : Nat
  j : Nat
  L : List Nat
  segs : List Seg
  e : Nat
  lo : Nat
  hi : Nat
  ps : Nat
  deriving Repr

def PS.push (t : PS) (m j : Nat) (L : List Nat) (new : List Seg) (de d ps : Nat) : PS :=
  let w := if Nat.log2 d < t.e then 1 else d / 2^t.e + 1
  ⟨m, j, L, new ++ t.segs, t.e + de, t.lo - w, t.hi + w, ps % 2⟩

/-- one move of the counter, at a tied state -/
def pstep (t : PS) : Option PS :=
  let m := t.m
  let j := t.j
  let e := t.e
  let s := t.ps
  let u := vp m
  let v0 := u.1
  let v1 := u.2
  if v0 + 2 ≤ j then
    some (t.push (m+1) (j - v0 - 1) t.L [.one 1 e ((s+j)%2)] 1 j j)
  else if j < v0 then
    let q := (v0 + vf (m-1) + 1) % 2
    let k := (v0 + 1 - j) / 2
    if 1 ≤ j ∧ 2 ≤ m ∧ (s + j + v0) % 2 = q then some (t.push m (j+2*k) t.L [.climb e k q] (3*k) (v0+1) s) else none
  else if m = 0 then none else
  match t.L with
  | [] => none
  | a :: L =>
    let v2 := v1 + v0 + 2
    let v3 := v2 + v1 + 2
    if j = v0 then
      let y1 := s + v0 + v1 + 2
      let S1 := s + a + y1
      let j1 := a + v0 + 2
      some (t.push (m+1) (a+1) L [.one 1 (e+1) ((S1+j1)%2), .one 1 e (y1%2)] 2 (8*(a+v3)+100) j1)
    else
      let N := s + j + 1
      let R := s + a
      let y1 := N + 1
      if a + 2 ≤ v1 then
        let y2 := N + R + a + v1 + 1
        let S2 := s + 1 + y1 + y2
        some (t.push (m+1) 1 ((a+1) :: L) [.one 1 (e+3) ((S2+v0)%2), .one 3 (e+1) (y2%2), .one 1 e (y1%2)] 4 (8*(a+v3)+100) v0)
      else if v1 + 2 ≤ a ∧ a + 3 ≤ v3 then
        let y2 := N + s + 1
        let y3 := v0 + 5
        some (t.push (m+1) 1 ((a+1) :: L) [.one 3 (e+2) (y3%2), .one 1 (e+1) (y2%2), .one 1 e (y1%2)] 4 (8*(a+v3)+100)
          (s+1+y1+y2+y3))
      else if v3 + 1 ≤ a ∧ a + 2 ≤ 2*v3 ∧ 3 ≤ v1 then
        let y2 := N + s + 1
        let N3 := N + s + (a + v1 + 1) + R + y1
        let y3 := N3 + 1
        let r := s + 1 + y1 + y2 + y3
        let y4 := r + v1 + 1
        let S := r + y4
        some (t.push (m+1) 3 ((a+1) :: L)
          [.one 1 (e+6) ((S+v0)%2), .one 7 (e+3) (y4%2), .one 1 (e+2) (y3%2), .one 1 (e+1) (y2%2), .one 1 e (y1%2)] 7
          (100*(a+v3)+100) v0)
      else none

/-- moves until `n` exact blocks are left -/
def prun (n : Nat) : Nat → PS → Option PS
  | 0, _ => none
  | f+1, t => if t.L.length ≤ n then some t else match pstep t with
    | none => none
    | some t' => prun n f t'


/-! ### The reader -/

/-- constants: precision, bounds of the logarithms of 2, 3, 7 and of `th B` -/
structure Con where
  P : Nat
  two : Int × Int
  three : Int × Int
  seven : Int × Int
  B : Int × Int
  up : Bool

variable (C : Con)

def Con.K (E : Nat) : Prec := ⟨C.P, E, C.two, C.up⟩
def Con.D : Int := 2 ^ C.P

/-- a block of size about `f * 2^e * B` -/
def Con.iv (f e : Nat) : Int × Int :=
  let l := if f = 1 then (0, 0) else if f = 3 then C.three else C.seven
  (C.B.1 + e * C.two.1 + l.1, C.B.2 + e * C.two.2 + l.2)

/-- level and parity of the counter, and the last block read -/
structure RS where
  m : Nat
  p : Nat
  f : Nat
  e : Nat
  deriving Repr, DecidableEq

def rdOne (E : Nat) (s : RS) (f e q : Nat) : Option RS :=
  if ¬ (f = 1 ∨ f = 3 ∨ f = 7) then none else
  match rd (C.K E) s.m s.p (C.iv s.f s.e) q (C.iv f e) with
  | none => none
  | some (m, p) => some ⟨m, p, f, e⟩

def rdPair (E : Nat) (s : RS) (e q : Nat) : Option RS :=
  match rdOne C E s 3 e q with
  | none => none
  | some s => rdOne C E s 1 (e+2) q

/-- far below the level only parities matter -/
def far (m p q : Nat) : Nat × Nat :=
  if p = pv m then (m+1, (q+1)%2)
  else if 1 = pv (m+1) then (m+2, q%2)
  else (m+3, (q+1)%2)

def farN : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, m, p, _ => (m, p)
  | n+1, m, p, q => let u := far m p q; farN n u.1 u.2 q

/-- `J` times 6 pairs, all far below the level -/
def farJump (E : Nat) (s : RS) (e q J : Nat) : Option RS :=
  let u := farN 12 (s.m % 3) s.p q
  let g := u.1 - s.m % 3
  if 0 ≤ C.two.2 ∧ C.three.2 ≤ 2 * C.two.2 ∧ s.f = 1 ∧ s.e + 1 = e ∧ 1 ≤ J ∧ u.2 = s.p ∧ g % 3 = 0 ∧ (C.iv 1 (e+18)).2 + (C.K E).e ≤ s.m * C.D ∧
      (C.iv 1 (e+18*J)).2 + (C.K E).e ≤ (s.m + g*(J-1) : Nat) * C.D
  then some ⟨s.m + g*J, s.p, 1, e+18*J-1⟩ else none

/-- a piece of the table: `[lo, hi]` in units of `2^(-P)`, level, parity -/
structure Cell where
  lo : Int
  hi : Int
  l : Nat
  p : Nat
  deriving Repr

/-- the far jump that is possible -/
def farMax (E : Nat) (s : RS) (e q k : Nat) : Nat :=
  let u := farN 12 (s.m % 3) s.p q
  let g := u.1 - s.m % 3
  let a := s.m * C.D - (C.iv 1 e).2 - (C.K E).e        -- a + g (J-1) D - 18 J two >= 0
  let c := 18 * C.two.2 - g * C.D
  let J := if c ≤ 0 then k / 6 else min (k/6) ((a - g * C.D) / c).toNat
  if u.2 = s.p ∧ g % 3 = 0 then J else 0

/-! ### Long stretches of even blocks: the table

`x` stands for `th s`, taken mod 6 in `[12, 18)` (up to the choice of the first cut), if the next two blocks are `3 s` and `4 s`.
A row `(a, b, i, l, p)`: from the cut `x = a log 2 + b log 3 + i` to the next one the counter is at level `l` with parity `p`. -/

def rows : List (Int × Int × Int × Nat × Nat) :=
  [(9, -1, 0, 10, 1), (0, -1, 13, 10, 1), (-2, 0, 14, 10, 1), (1, 0, 10, 10, 1), (18, -1, -12, 12, 1), (9, -1, 1, 10, 1), (0, -1, 14, 10, 1), (4, 0, 6, 11, 1), (-2, 0, 15, 11, 1), (6, -1, 6, 12, 1), (1, 0, 11, 12, 1), (0, -1, 15, 12, 1), (-2, 0, 16, 12, 1), (15, -1, -6, 14, 0), (6, -1, 7, 12, 1), (1, 0, 12, 12, 1), (0, -1, 16, 12, 1), (3, -1, 12, 14, 0), (-2, 0, 17, 14, 0), (24, -1, -18, 15, 0), (15, -1, -5, 14, 0), (6, -1, 8, 15, 0), (1, 0, 13, 15, 0), (0, -1, 17, 15, 0), (12, -1, 0, 14, 0), (3, -1, 13, 15, 0), (-2, 0, 18, 15, 0), (1, 0, 14, 15, 0), (0, -1, 18, 15, 0), (21, -1, -12, 17, 1), (12, -1, 1, 15, 0), (3, -1, 14, 17, 1), (-2, 0, 19, 17, 1), (1, 0, 15, 17, 1)]

def cut (r : Int × Int × Int × Nat × Nat) : Int := r.1 * C.two.1 + r.2.1 * C.three.1 + r.2.2.1 * C.D

def cellsAux (last : Int) : List (Int × Int × Int × Nat × Nat) → List Cell
  | [] => []
  | [r] => [⟨cut C r, last, r.2.2.2.1, r.2.2.2.2⟩]
  | r :: r' :: l => ⟨cut C r, cut C r', r.2.2.2.1, r.2.2.2.2⟩ :: cellsAux last (r' :: l)

/-- the first cut -/
def cut0 : Int := cut C (9, -1, 0, 10, 1)

def cells : List Cell := cellsAux C (cut0 C + 6 * C.D) rows

/-- what stays free around each cut -/
def Con.g (E : Nat) : Int := 3 * (C.K E).e

/-- in every cell that `[lo, hi]` meets, moved by up to two turns, the table says level `l`, parity `p` -/
def okAt (cs : List Cell) (E : Nat) (lo hi : Int) (l : Int) (p : Nat) : Bool :=
  cs.all fun c => [-1, 0, 1, 2].all fun d : Int =>
    hi < c.lo + C.g E + 6*d*C.D ∨ c.hi - C.g E + 6*d*C.D < lo ∨ (l = c.l + 6*d ∧ p = c.p)

/-- the table is right: two blocks lead from the state at `x` to the state at `x + 3 log 2` -/
def tableOk (cs : List Cell) (E : Nat) : Bool :=
  let w := C.B.2 - C.B.1
  let g := C.g E
  cs.all fun c => match rd2 (C.K E) c.l c.p (c.lo + g - C.two.2, c.hi - g - C.two.1 + w) 0
      (c.lo + g + C.three.1, c.hi - g + C.three.2 + w) (c.lo + g + 2*C.two.1, c.hi - g + 2*C.two.2 + w) with
    | none => false
    | some (l, p) => okAt C cs E (c.lo + g + 3*C.two.1) (c.hi - g + 3*C.two.2) l p

/-- all cells are in one turn, which starts at `b`, and `3 log 2` is less than a turn -/
def rangeOk (cs : List Cell) (b : Int) : Bool :=
  0 < C.two.1 ∧ C.two.2 < 2 * C.D ∧ cs.all fun c => b ≤ c.lo ∧ c.hi ≤ b + 6 * C.D

/-- continued fraction of `a / b`: numerators and denominators -/
def convs : Nat → Int → Int → Int → Int → Int → Int → List (Int × Int)
  | 0, _, _, _, _, _, _ => []
  | n+1, a, b, h1, h2, k1, k2 => if b = 0 then [] else
    let c := a / b
    let h := c * h1 + h2
    let k := c * k1 + k2
    (h, k) :: convs n b (a - c*b) h h1 k k1

/-- Baker-Davenport with one convergent: `x + 3 n log 2` stays `g` away from the cut mod 1 for `n ≤ k`, `x` in `t` -/
def bdOk (g : Int) (t : Int × Int) (k : Nat) (c : Int) (r : Int × Int) : Bool :=
  let q := r.2
  let e := (max (q * (3 * C.two.1) - r.1 * C.D).natAbs (q * (3 * C.two.2) - r.1 * C.D).natAbs : Nat)
  let a := q * (t.1 - c)
  let b := q * (t.2 - c)
  let f := a / C.D * C.D
  0 < q ∧ q * g + k * e < min (a - f) (f + C.D - b)

def clear (cv : List (Int × Int)) (cs : List Cell) (g : Int) (t : Int × Int) (k : Nat) : Bool :=
  let cv' := (cv.filter fun r => (k:Int) ≤ r.2).take 25
  cs.all fun c => cv'.any fun r => bdOk C g t k c.lo r

/-- the cell of `t` moved by `3 v`: the turns and the cell -/
def findCell (cs : List Cell) (g : Int) (t : Int × Int) (v : Nat) : Option (Nat × Cell) :=
  match cs with
  | [] => none
  | c0 :: _ =>
    let z := ((t.1 - 3*v*C.D - c0.lo) / (6*C.D)).toNat
    match cs.find? fun c => c.lo + g + (6*z+3*v)*C.D ≤ t.1 ∧ t.2 ≤ c.hi - g + (6*z+3*v)*C.D with
    | none => none
    | some c => some (z, c)

/-- all `k` pairs in one step -/
def jump (cv : List (Int × Int)) (cs : List Cell) (E : Nat) (s : RS) (e q k v : Nat) : Option RS :=
  let g := C.g E
  let t := C.iv 1 e
  let t' := C.iv 1 (e + 3*k)
  match findCell C cs g t v, findCell C cs g t' v with
  | some (z, c), some (z', c') =>
    if q = 0 ∧ s.f = 1 ∧ s.e + 1 = e ∧ 2*E + 40 ≤ s.m ∧ s.m = c.l + 6*z + 3*v ∧ s.p = c.p ∧
      clear C cv cs g t k ∧ okAt C cs E (t'.1 - (6*z'+3*v)*C.D) (t'.2 - (6*z'+3*v)*C.D) c'.l c'.p
    then some ⟨c'.l + 6*z' + 3*v, c'.p, 1, e + 3*k - 1⟩ else none
  | _, _ => none

/-- one climb.  `E1` for single blocks, `E2` for long stretches -/
def rdClimb (cv : List (Int × Int)) (cs : List Cell) (E1 E2 : Nat) : Nat → RS → Nat → Nat → Nat → Option RS
  | 0, _, _, _, _ => none
  | n+1, s, e, q, k =>
    if k = 0 then some s else
    let j := if k < 100 ∨ q ≠ 0 ∨ (C.iv 1 e).2 + 12 * C.D < s.m * C.D then none else (jump C cv cs E2 s e q k 0).or (jump C cv cs E2 s e q k 1)
    match j with
    | some s => some s
    | none =>
      let J := if k < 12 then 0 else farMax C E1 s e q k
      match (if 1 ≤ J ∧ 6*J ≤ k then farJump C E1 s e q J else none) with
      | some s => rdClimb cv cs E1 E2 n s (e+18*J) q (k-6*J)
      | none => match rdPair C E1 s e q with
        | none => none
        | some s => rdClimb cv cs E1 E2 n s (e+3) q (k-1)

/-- the fatal block, after at most two passed ones -/
def isFatal (E : Nat) (s : RS) (f e : Nat) : Bool :=
  match ups (C.K E) s.m s.p (C.iv s.f s.e) with
  | none => false
  | some (l, p) =>
    decide (p ≠ pv l ∧ (l+3) * C.D + C.two.2 + (C.K E).e ≤ (C.iv f e).1)

/-- read the segments up to the fatal block: the number of segments behind it -/
def rdSegs (cv : List (Int × Int)) (cs : List Cell) (E1 E2 n : Nat) : RS → List Seg → Option Nat
  | _, [] => none
  | s, .one f e q :: ss => if isFatal C E1 s f e ∧ (f = 1 ∨ f = 3 ∨ f = 7) then some ss.length else
    match rdOne C E1 s f e q with
    | none => none
    | some s => rdSegs cv cs E1 E2 n s ss
  | s, .climb e k q :: ss => match rdClimb C cv cs E1 E2 n s e q k with
    | none => none
    | some s => rdSegs cv cs E1 E2 n s ss

/-- the counter through exact blocks, down to `x ≤ v m` after the last one: level and counter -/
def rdExact : Nat → Nat → Nat → List Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | n+1, m, x, l =>
    let v0 := vf m
    if v0 + 2 ≤ x then rdExact n (m+1) (x - v0 - 1) l
    else if x < v0 then
      if 1 ≤ x ∧ 2 ≤ m then match l with
        | [] => some (m, x)
        | _ => rdExact n m (x + 2*((v0 + 1 - x)/2)) l
      else none
    else match m, l with
      | _, [] => if x = v0 then some (m, x) else none
      | 0, _ => none
      | m+1, a :: l =>
        if x = v0 then rdExact n (m+2) (a+1) l
        else if a = vf (m+2) ∨ a = vf (m+2) + 1 ∨ a + 1 = vf (m+4) ∨ a = vf (m+4) ∨ 2 * vf (m+4) ≤ a + 1 then none
        else rdExact n (m+2) (if vf (m+2) < a then 3 else 1) ((a+1) :: l)

/-! ### All together -/

/-- integer square root (Newton, from above) -/
def isqrt (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, x => x
    | f+1, x => let y := (x + n / x) / 2; if x ≤ y then x else go f y
  go (Nat.log2 n + 10) (2^(Nat.log2 n / 2 + 1))

/-- bounds of `log_phi (n / 2^k)`, between 0 and 2, in units of `2^(-P)` -/
def lgP (P : Nat) (n k : Nat) : Option (Int × Int) :=
  let Q := 2*P + 100
  let r := isqrt (5 * 2^(2*Q))
  let z := n * 2^Q / 2^k
  if r * r ≤ 5 * 2^(2*Q) ∧ 5 * 2^(2*Q) < (r+1) * (r+1) then lg P Q ((2^Q + r) / 2, (2^Q + r) / 2 + 1) z (z+1) else none

/-- the constants for `B` between `lo` and `hi` -/
def mkCon (P lo hi : Nat) : Option Con :=
  let D : Int := 2^P
  let k := Nat.log2 lo
  match lgP P 2 0, lgP P 3 1, lgP P 7 2, lgP P 5 2, lgP P lo k, lgP P hi k with
  | some two, some s, some u, some w, some b0, some b1 =>
    some ⟨P, two, (s.1 + two.1, s.2 + two.2), (u.1 + 2*two.1, u.2 + 2*two.2),
      (b0.1 + k*two.1 + (w.1 + 2*two.1) / 2 - 3*D, b1.2 + k*two.2 + (w.2 + 2*two.2) / 2 + 1 - 3*D), true⟩
  | _, _, _, _, _, _ => none

end H97509
