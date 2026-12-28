import RowLaw

/-!
# Many letters at once: fast reading for rows of counters

A row is a pair (n, P): its size and its polynomial as a number (bit j = coefficient of `x^j`).  Letters are the bits of a number,
first letter lowest, `1 = G`.
-/

namespace RowFast

/-- A row as a number. -/
def pol : List Nat → Nat
  | [] => 0
  | _ :: r => 1 <<< RowLaw.size r ^^^ pol r

/-- What a block of letters does: the letters written, `A`, `B`, the numbers of `Z` written and read. -/
structure R where
  out : Nat
  A : Nat
  B : Nat
  E : Nat
  Z : Nat
  deriving Inhabited

@[inline] def low (x m : Nat) : Nat := x &&& ((1 <<< m) - 1)

/-- Remainder modulo `1 + x^m` for numbers of at most `2 m` bits. -/
@[inline] def fold (x m : Nat) : Nat := if x < 1 <<< m then x else low x m ^^^ (x >>> m)

/-- One letter. -/
def one (c Q _v inp : Nat) : R :=
  if c = 0 then ⟨0, 0, 0, 0, 0⟩ else
  let l := inp % 2
  let o := l ^^^ Q
  ⟨o, 1 - o, 1 - l, 1 - o, 1 - l⟩

/-- `2^i` and `2^(2^i) - 1`. -/
def pwTab : Array Nat := Array.ofFn (n := 60) fun i => 2 ^ i.val
def mskTab : Array Nat := Array.ofFn (n := 28) fun i => 2 ^ 2 ^ i.val - 1
@[inline] def pw (i : Nat) : Nat := if h : i < pwTab.size then pwTab[i] else 2 ^ i
@[inline] def msk (i : Nat) : Nat := if h : i < mskTab.size then mskTab[i] else 2 ^ 2 ^ i - 1

/-- `h = 2^i` letters and then the rest, `h` halved each time; `base` does `2^i0` letters. -/
@[specialize] def big (base : Nat → Nat → Nat → Nat → R) (i0 : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → R
  | 0, _, c, Q, v, inp => base c Q v inp
  | k + 1, h2, c, Q, v, inp =>
    let h := h2 >>> 1
    let M := msk (i0 + k)
    let q := (Q &&& M) ^^^ (Q >>> h)
    if c ≤ h then big base i0 k h c q v inp else
    let r1 := big base i0 k h h q v (inp &&& M)
    let v1 := v + r1.E + h2 - r1.Z
    let t := (Q <<< r1.E) ^^^ r1.A ^^^ (r1.B <<< (v1 % h2))
    let r2 := big base i0 k h (c - h) ((t ^^^ (t >>> h2)) &&& M) v1 (inp >>> h)
    ⟨r1.out ^^^ (r2.out <<< h), (r1.A <<< r2.E) ^^^ r2.A ^^^ (r2.A <<< h), (r1.B <<< r2.Z) ^^^ r2.B ^^^ (r2.B <<< h),
      r1.E + r2.E, r1.Z + r2.Z⟩

structure RU where
  out : UInt64
  A : UInt64
  B : UInt64
  E : UInt64
  Z : UInt64
  deriving Inhabited

def pack (r : R) : Nat := r.out + r.A * 256 + r.B * 65536 + r.E * 16777216 + r.Z * 268435456

/-- The answers for at most 8 letters; the letters come with a `1` behind them. -/
def mkTab (n : Nat) : Array Nat := Array.ofFn (n := n) fun i =>
  let c := (i.val % 512).log2
  pack (big one 0 3 8 c (i.val / 4096) (i.val / 512 % 8) (i.val % 512 - 2 ^ c))

def tab : Array Nat := mkTab 1048576

@[inline] def u8 (c Q v inp : UInt64) : RU :=
  let t := (tab[(Q * 4096 + v % 8 * 512 + (((1 : UInt64) <<< c) + inp) : UInt64).toNat]!).toUInt64
  ⟨t % 256, t / 256 % 256, t / 65536 % 256, t / 16777216 % 16, t / 268435456⟩

@[inline] def step (h : UInt64) (f : UInt64 → UInt64 → UInt64 → UInt64 → RU) (c Q v inp : UInt64) : RU :=
  let M := (1 <<< h) - 1
  let q := (Q &&& M) ^^^ (Q >>> h)
  if c ≤ h then f c q v inp else
  let r1 := f h q v (inp &&& M)
  let v1 := v + r1.E - r1.Z
  let t := (Q <<< r1.E) ^^^ r1.A ^^^ (r1.B <<< (v1 &&& (2 * h - 1)))
  let r2 := f (c - h) ((t ^^^ (t >>> (2 * h))) &&& M) v1 (inp >>> h)
  ⟨r1.out ^^^ (r2.out <<< h), (r1.A <<< r2.E) ^^^ r2.A ^^^ (r2.A <<< h), (r1.B <<< r2.Z) ^^^ r2.B ^^^ (r2.B <<< h),
    r1.E + r2.E, r1.Z + r2.Z⟩

def u16 (c Q v inp : UInt64) : RU := step 8 u8 c Q v inp
def u32 (c Q v inp : UInt64) : RU := step 16 u16 c Q v inp

@[inline] def rot (x s : UInt64) : UInt64 := (x <<< s) ||| (x >>> (64 - s))

def u64 (c Q v inp : UInt64) : RU :=
  let M : UInt64 := 0xffffffff
  let q := (Q &&& M) ^^^ (Q >>> 32)
  if c ≤ 32 then u32 c q v inp else
  let r1 := u32 32 q v (inp &&& M)
  let v1 := v + r1.E - r1.Z
  let r2 := u32 (c - 32) ((rot Q r1.E ^^^ r1.A ^^^ rot r1.B (v1 &&& 63)) &&& M) v1 (inp >>> 32)
  ⟨r1.out ^^^ (r2.out <<< 32), (r1.A <<< r2.E) ^^^ r2.A ^^^ (r2.A <<< 32), (r1.B <<< r2.Z) ^^^ r2.B ^^^ (r2.B <<< 32),
    r1.E + r2.E, r1.Z + r2.Z⟩

@[inline] def base (c Q v inp : Nat) : R :=
  let r := u64 c.toUInt64 Q.toUInt64 v.toUInt64 inp.toUInt64
  ⟨r.out.toNat, r.A.toNat, r.B.toNat, r.E.toNat, r.Z.toNat⟩

/-! Twice as many letters: a word of `2 m` bits is a pair of words of `m` bits. -/

structure RW (α : Type) where
  out : α
  A : α
  B : α
  E : UInt64
  Z : UInt64

/-- What is needed of words of `m` bits: `shl x s` keeps the low `m` bits, `shr x s` drops `s` bits, `s ≤ m`. -/
structure Ops (α : Type) where
  m : UInt64
  zero : α
  xor : α → α → α
  shl : α → UInt64 → α
  shr : α → UInt64 → α

@[inline] def op64 : Ops UInt64 where
  m := 64
  zero := 0
  xor a b := a ^^^ b
  shl x s := if s < 64 then x <<< s else 0
  shr x s := if s < 64 then x >>> s else 0

structure U2 where
  a : UInt64
  b : UInt64

@[inline] def op128 : Ops U2 where
  m := 128
  zero := ⟨0, 0⟩
  xor x y := ⟨x.a ^^^ y.a, x.b ^^^ y.b⟩
  shl x s := if s < 64 then ⟨op64.shl x.a s, op64.shl x.b s ^^^ op64.shr x.a (64 - s)⟩ else ⟨0, op64.shl x.a (s - 64)⟩
  shr x s := if s < 64 then ⟨op64.shr x.a s ^^^ op64.shl x.b (64 - s), op64.shr x.b s⟩ else ⟨op64.shr x.b (s - 64), 0⟩

/-- `2 m` letters from two times `m`; everything comes in two halves. -/
@[inline] def dbl {α : Type} (o : Ops α) (f : UInt64 → α → UInt64 → α → RW α) (c : UInt64) (Q0 Q1 : α) (v : UInt64) (i0 i1 : α) :
    RW (α × α) :=
  let q := o.xor Q0 Q1
  if c ≤ o.m then
    let r := f c q v i0
    ⟨(r.out, o.zero), (r.A, o.zero), (r.B, o.zero), r.E, r.Z⟩
  else
    let r1 := f o.m q v i0
    let v1 := v + r1.E - r1.Z
    let w := v1 &&& (2 * o.m - 1)
    let N := o.xor (o.xor (o.shl Q0 r1.E) (o.shr Q1 (o.m - r1.E)))
      (o.xor r1.A (if w ≤ o.m then o.shl r1.B w else o.shr r1.B (2 * o.m - w)))
    let r2 := f (c - o.m) N v1 i1
    ⟨(r1.out, r2.out), (o.xor (o.shl r1.A r2.E) r2.A, o.xor (o.shr r1.A (o.m - r2.E)) r2.A),
      (o.xor (o.shl r1.B r2.Z) r2.B, o.xor (o.shr r1.B (o.m - r2.Z)) r2.B), r1.E + r2.E, r1.Z + r2.Z⟩

@[inline] def u64' (c Q v inp : UInt64) : RW UInt64 := let r := u64 c Q v inp; ⟨r.out, r.A, r.B, r.E, r.Z⟩

def u128 (c : UInt64) (Q : U2) (v : UInt64) (inp : U2) : RW U2 :=
  let r := dbl op64 u64' c Q.a Q.b v inp.a inp.b
  ⟨⟨r.out.1, r.out.2⟩, ⟨r.A.1, r.A.2⟩, ⟨r.B.1, r.B.2⟩, r.E, r.Z⟩

def u256 (c : UInt64) (Q0 Q1 : U2) (v : UInt64) (i0 i1 : U2) : RW (U2 × U2) := dbl op128 u128 c Q0 Q1 v i0 i1

@[inline] def toU2 (x : Nat) : U2 := ⟨x.toUInt64, (x >>> 64).toUInt64⟩
@[inline] def ofU2 (x : U2) : Nat := x.a.toNat ^^^ x.b.toNat <<< 64
@[inline] def ofU4 (x : U2 × U2) : Nat := ofU2 x.1 ^^^ ofU2 x.2 <<< 128

def base4 (c Q v inp : Nat) : R :=
  let r := u256 c.toUInt64 (toU2 Q) (toU2 (Q >>> 128)) v.toUInt64 (toU2 inp) (toU2 (inp >>> 128))
  ⟨ofU4 r.out, ofU4 r.A, ofU4 r.B, r.E.toNat, r.Z.toNat⟩

/-- At most `2^i` letters, `i ≥ 6`. -/
def rec (i c Q v inp : Nat) : R := if i < 8 then big base 6 (i - 6) (pw i) c Q v inp else big base4 8 (i - 8) (pw i) c Q v inp

/-- Remainder modulo `1 + x^(2^i)` of a number below `2^(2^(i + j))`. -/
def folds : Nat → Nat → Nat → Nat
  | 0, _, P => P
  | j + 1, i, P => folds j i ((P &&& msk (i + j)) ^^^ (P >>> pw (i + j)))

/-- Solves `y = P + P / x^m`. -/
def undo : Nat → Nat → Nat → Nat
  | 0, _, y => y
  | j + 1, m, y => undo j (2 * m) (y ^^^ (y >>> m))

/-- `2^(lg n i) 2^i > n`. -/
@[inline] def lg (n i : Nat) : Nat := let t := n.log2 + 1; if t ≤ i then 0 else t - i

/-- Divides by `(1 + x)^c`; the quotient has at most `n` bits. -/
def divs (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, S => S
  | i + 1, c, S =>
    let m := pw i
    if (c >>> i) % 2 = 1 then divs n i c (undo (lg (n + m) i) m (S >>> m)) else divs n i c S

structure Row where
  n : Nat
  P : Nat
  deriving Inhabited, Repr, BEq

/-- A row reads `c <= 2^i` letters, `i ≥ 6`. -/
def block (i c : Nat) (r : Row) (inp : Nat) : Nat × Row :=
  let q := rec i c (folds (lg r.n i) i r.P) r.n inp
  let n' := r.n + q.E - q.Z
  (q.out, ⟨n', divs n' (c.log2 + 1) c ((r.P <<< q.E) ^^^ q.A ^^^ (q.B <<< n'))⟩)

/-- A row reads `len` letters. -/
def read (r : Row) (len inp : Nat) : Nat × Row :=
  if r.n = 0 || len = 0 then (inp, r) else
  let k := 6 + lg (len - 1) 6
  let j := 6 + lg r.n 7
  if k ≤ j then block k len r inp else go j (pw j) (len / pw j + 1) r len inp
where go (j m : Nat) : Nat → Row → Nat → Nat → Nat × Row
  | 0, r, _, inp => (inp, r)
  | f + 1, r, len, inp =>
    if len ≤ m then block j len r inp else
    let a := block j m r (inp &&& msk j)
    let b := go j m f a.2 (len - m) (inp >>> m)
    (a.1 ^^^ (b.1 <<< m), b.2)

end RowFast
