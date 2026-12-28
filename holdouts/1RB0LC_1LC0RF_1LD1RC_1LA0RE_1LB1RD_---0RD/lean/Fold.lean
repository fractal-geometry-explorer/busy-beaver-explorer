import Machine

/-!
# The fast run: `2^j` round trips as one operation on the word

The tape is a few cells `L`, a word of 4-cell letters (`1110` = 1, `1111` = 0) and a few cells `R`.  One round trip replaces the
word by its running XOR and changes the two ends (`trip`).  Running XORs are linear, and so `2^j` trips of a long word need
only the trips of a short word: the letters near the two ends and, in between, the XOR of all chunks of `2^j` letters
(`mid`, `run`, `big`).  The proofs are in `FoldWord.lean`, `FoldTrip.lean` and `FoldMany.lean`.
-/

namespace H174142
namespace Fold
open TM

/-! ## The program -/

/-- A word of letters: `n` letters, letter `i` is bit `i` of `x` (1 = `1110`, 0 = `1111`), the leftmost first. -/
structure W where
  n : Nat
  x : Nat

def W.cat (a b : W) : W := ⟨a.n + b.n, (a.x % 2 ^ a.n) ||| b.x <<< a.n⟩
def W.take (a : W) (k : Nat) : W := ⟨k, a.x % 2 ^ k⟩
def W.drop (a : W) (k : Nat) : W := ⟨a.n - k, a.x >>> k⟩

/-- Running parities of `n` bits: `f` doublings, from distance `s`. -/
def dbl : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f + 1, s, x => dbl f (2 * s) (x ^^^ x <<< s)

def lg : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n ≤ 1 then 0 else lg f ((n + 1) / 2) + 1

/-- Enough doublings for `n` bits. -/
def lg' (n : Nat) : Nat := if n ≤ 2 ^ lg 64 n then lg 64 n else n

def pre (s : Bool) (a : W) : W :=
  let y := dbl (lg' a.n) 1 a.x % 2 ^ a.n
  ⟨a.n, if s then y ^^^ (2 ^ a.n - 1) else y⟩

/-- State `D` (true) or `C`. -/
@[inline] def dc (s : Bool) : St := if s then .D else .C

/-- The cells left of `M`, nearest first, and the cells right of the head, up to the edge. -/
inductive ZR where
  | out (l : List Bool) (q : St)
  | bad

/-- The machine on `l`, then blank, to the left; it stops when the cells on the right run out. -/
def runL : Nat → List Bool → List Bool → St → ZR
  | 0, _, _, _ => .bad
  | _ + 1, l, [], q => .out l q
  | f + 1, l, c :: r, q =>
    match q, c with
    | .A, false => runL f (true :: l) r .B
    | .A, true => (match l with | a :: l => runL f l (a :: false :: r) .C | [] => runL f [] (false :: false :: r) .C)
    | .B, false => (match l with | a :: l => runL f l (a :: true :: r) .C | [] => runL f [] (false :: true :: r) .C)
    | .B, true => runL f (false :: l) r .F
    | .C, false => (match l with | a :: l => runL f l (a :: true :: r) .D | [] => runL f [] (false :: true :: r) .D)
    | .C, true => runL f (true :: l) r .C
    | .D, false => (match l with | a :: l => runL f l (a :: true :: r) .A | [] => runL f [] (false :: true :: r) .A)
    | .D, true => runL f (false :: l) r .E
    | .E, false => (match l with | a :: l => runL f l (a :: true :: r) .B | [] => runL f [] (false :: true :: r) .B)
    | .E, true => runL f (true :: l) r .D
    | .F, false => .bad
    | .F, true => runL f (false :: l) r .D

def let4 (b : Bool) : List Bool := [true, true, true, !b]

/-- Go on to the right into the word until the head enters a letter in state `C` or `D`, with a 1 behind it. -/
def goL : Nat → List Bool → List Bool → St → W → Option (List Bool × Bool × W)
  | 0, _, _, _, _ => none
  | f + 1, l, r, q, u =>
    match runL 1000000 l r q with
    | .bad => none
    | .out l q =>
      if (q == .D || q == .C) && l.head? == some true then some (l, q == .D, u)
      else if u.n = 0 then none
      else goL f l (let4 (u.x.testBit 0)) q (u.drop 1)

/-- Take back letters that the head has just passed. -/
def relL : Nat → List Bool → Bool → W → List Bool × Bool × W
  | 0, l, s, u => (l, s, u)
  | f + 1, l, s, u =>
    match l, s with
    | true :: false :: true :: false :: true :: l, true => relL f (true :: l) true (W.cat ⟨1, 0⟩ u)
    | true :: true :: true :: false :: true :: l, false => relL f (true :: l) true (W.cat ⟨1, 1⟩ u)
    | true :: true :: true :: true :: true :: l, false => relL f (true :: l) false (W.cat ⟨1, 0⟩ u)
    | true :: false :: true :: true :: true :: l, true => relL f (true :: l) false (W.cat ⟨1, 1⟩ u)
    | _, _ => (l, s, u)

/-- The way the head comes back into the word: `true` for `D` in front of `1 0`, `false` for `C` in front of `0 1 1 0`. -/
abbrev Mode := Bool

def modeIn (m s : Bool) : List Bool × St := if m then ([!s, true, false], .D) else ([!s, false, true, true, false], .C)

/-- `r`, at least one cell long. -/
@[inline] def pad (r : List Bool) : List Bool := match r with | [] => [false] | r => r

/-- The cells at the head are those of a mode, with a single 1 between the head and the last letter. -/
@[inline] def atMode (w : Bool) (l r : List Bool) (q : St) : Option (Mode × List Bool) :=
  match l, q, r with
  | [true], .D, a :: true :: false :: r => if a == w then some (true, r) else none
  | [true], .C, a :: false :: true :: true :: false :: r => if a == w then some (false, r) else none
  | _, _, _ => none

/-- One step of the machine that needs only the cells of `l` and `r`. -/
@[inline] def stepR (l r : List Bool) (q : St) : Option (List Bool × List Bool × St) :=
  match r with
  | [] => none
  | c :: r =>
    match trans q c with
    | none => none
    | some (b, .R, q) => some (b :: l, r, q)
    | some (b, .L, q) => match l with | [] => none | a :: l => some (l, a :: b :: r, q)

/-- The right end: `r` cells, then blank.  `l` are the cells between the last letter and the head, nearest first, with the
last cell of that letter, a 1.  It stops at the cells of a mode. -/
def runR : Nat → Bool → List Bool → List Bool → St → Option (Mode × List Bool)
  | 0, _, _, _, _ => none
  | f + 1, w, l, r, q =>
    match atMode w l (pad r) q with
    | some x => some x
    | none =>
      match stepR l (pad r) q with
      | none => none
      | some (l, r, q) => runR f w l r q

/-- The right end with as many letters of `v` as it needs. -/
def goR : Nat → Bool → List Bool → W → Option (Mode × List Bool × W)
  | 0, _, _, _ => none
  | f + 1, s, r, v =>
    match runR 1000000 (!s) [true] r (dc s) with
    | some (m, r') => some (m, r', v)
    | none =>
      if v.n = 0 then none
      else
        let b := v.x.testBit (v.n - 1)
        goR f (xor s b) (let4 b ++ r) (v.take (v.n - 1))

def relR : Nat → List Bool → W → List Bool × W
  | 0, r, v => (r, v)
  | f + 1, r, v =>
    match r with
    | true :: true :: true :: a :: c :: r => relR f (c :: r) (W.cat v ⟨1, if a then 0 else 1⟩)
    | r => (r, v)

/-- `L`, state, letters left of the middle, the middle, letters right of it, `R`. -/
structure Sy where
  L : List Bool
  s : Bool
  u : W
  F : Nat
  v : W
  R : List Bool
  /-- A number of steps that the machine has made for certain (counted for a middle of `2^j` letters). -/
  t : Int

/-- One round trip; the middle is any nonempty word of parity `F`. -/
def trip (S : Sy) : Option Sy :=
  let u1 := pre S.s S.u
  let s1 := if S.u.n = 0 then S.s else u1.x.testBit (S.u.n - 1)
  let s2 := xor s1 (S.F.testBit 0)
  let v1 := pre s2 S.v
  let s3 := if S.v.n = 0 then s2 else v1.x.testBit (S.v.n - 1)
  if S.L.head? != some true then none else
  match goR 20 s3 S.R S.v with
  | none => none
  | some (m, r, v) =>
    let (r, v1) := relR 1000000 r (v1.take v.n)
    match goL 1000 S.L (modeIn m S.s).1 (modeIn m S.s).2 u1 with
    | none => none
    | some (l, s, u) =>
      let (l, s, u') := relL 1000000 l s u
      some ⟨l, s, u', if s2 then 1 else 0, v1, r, S.t + 12 * (S.u.n + 1 + v.n) - 8 * (u'.n - u.n)⟩

/-- The chunks of `h` letters of a word, xored up from the left: the last one, and all of them after the change `p`. -/
def foldW (h : Nat) : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | r + 1, x, a => foldW h r (x >>> h) (a ^^^ x % 2 ^ h)

def scanW (h : Nat) : Nat → Nat → Nat → W
  | 0, _, _ => ⟨0, 0⟩
  | r + 1, x, p => let q := p ^^^ x % 2 ^ h; W.cat ⟨h, q⟩ (scanW h r (x >>> h) q)

/-- Letters kept next to the left end. -/
def B : Nat := 120

/-- `2^j` round trips of a word with a long middle, given `2^j` round trips of short ones. -/
def mid (g : Sy → Option Sy) (h : Nat) (S : Sy) : Option Sy :=
  let a := (S.u.n - B) / h
  let b := (S.v.n - 2 - h) / h
  let k := S.u.n - a * h
  let M := W.cat (W.cat (S.u.drop k) ⟨2 * h, S.F⟩) (S.v.take (b * h))
  let r := a + 2 + b
  let f := foldW h r M.x 0
  match g ⟨S.L, S.s, S.u.take k, f, S.v.drop (b * h), S.R, S.t⟩ with
  | none => none
  | some T =>
    let N := scanW h r M.x (f ^^^ T.F)
    some ⟨T.L, T.s, W.cat T.u (N.take (a * h)), (N.x >>> (a * h)) % 2 ^ (2 * h), W.cat (N.drop (a * h + 2 * h)) T.v, T.R, T.t + 12 * (((a + 1 + b) * h * h : Nat) : Int)⟩

def run : Nat → Sy → Option Sy
  | 0, S => trip S
  | j + 1, S =>
    match mid (run j) (2 ^ j) S with
    | none => none
    | some S => mid (run j) (2 ^ j) S

/-- `2^j` round trips of the whole word `u`: its middle part has a multiple of `2^j` letters. -/
def big (j : Nat) (L : List Bool) (s : Bool) (w : W) (R : List Bool) (t : Int) : Option (List Bool × Bool × W × List Bool × Int) :=
  let h := 2 ^ j
  let v := h + 2
  let r := (w.n - v - B) / h
  if r = 0 then none
  else
    let k := w.n - v - r * h
    let M := (w.drop k).x % 2 ^ (r * h)
    let f := foldW h r M 0
    match run j ⟨L, s, w.take k, f, w.drop (k + r * h), R, t⟩ with
    | none => none
    | some T => some (T.L, T.s, W.cat T.u (W.cat (scanW h r M (f ^^^ T.F)) T.v), T.R, T.t + 12 * (((r - 1) * h * h : Nat) : Int))

/-- Rounds of `big`, each with chunks of about an eighth of the word, until `goal` steps are counted. -/
def go (goal : Int) : Nat → List Bool → Bool → W → List Bool → Int → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, L, s, w, R, t =>
    if goal ≤ t then true
    else
      match big (Nat.log2 (w.n / 8)) L s w R t with
      | none => false
      | some (L, s, w, R, t) => go goal f L s w R t

/-- The tape after 3,005,323 steps, state `D`: the cells left of the head, 485 letters, the cells right of them. -/
def L0 : List Bool := [1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1].map (· == 1)
def w0 : W := ⟨485, 17294397987690978086572568301866966520951947159755418476890599681366351450148828083896309640143781172146094619145278819710365438187748541288240088⟩
def R0 : List Bool := List.replicate 7 true

/-- Without the 0s at the far end. -/
def trim : List Bool → List Bool
  | [] => []
  | a :: w => match a, trim w with
    | false, [] => []
    | a, w => a :: w

end Fold
end H174142
