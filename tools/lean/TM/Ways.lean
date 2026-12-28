import Std.Data.HashMap

/-!
# A run in blocks of cells that remembers its loops

The tape is cut into blocks of `k` cells, and a run of equal blocks is one entry.  The head stands at the border of two blocks, with the block `b` behind
it, so small turns across a border stay inside one move (the usual "back symbol").  A count is `c + v i`: a small known part `c` and a large number `v i`
that the moves never look at.  So one run of moves holds for all large numbers at once.

* `search` (not verified) runs on until the same blocks come back with other counts, and proposes a `Way`: `n` moves, new names for the counts, then a
  round of `p` turns that changes them by `d`.
* `Way.ok` checks it: the moves are run with the large numbers left open.
* `Way.app` takes as many rounds as fit, with one division and one multiplication for each count that changes.
* `drive` keeps the checked ways in a table.  In many machines the same few hundred forms come back all the time, so nearly every jump is a look-up.

Works well when all long parts of the tape have periods that divide `k`.  `TM/WaysRun.lean` proves that what `drive` reaches, the machine reaches
(`no_halt`).  First written for `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB`, on that machine's own block map.
-/

namespace TM.Ways

/-- The number `c + v i`; index 0 is for constants (`v 0 = 0`). -/
structure Num where
  c : Nat
  i : Nat
  deriving DecidableEq, Repr, Inhabited

@[inline] def Num.k (c : Nat) : Num := ⟨c, 0⟩
@[inline] def Num.up (n : Num) (k : Nat) : Num := ⟨n.c + k, n.i⟩

/-- The sum, when one of the two is a constant. -/
@[inline] def Num.add? (x y : Num) : Option Num := if x.i = 0 then some ⟨x.c + y.c, y.i⟩ else if y.i = 0 then some ⟨x.c + y.c, x.i⟩ else none


/-! ## Blocks of `k` cells -/

/-- The table of a machine on states 0 to 5: `none` for a halt, or (write, moves right, next state). -/
abbrev Tab := Nat → Bool → Option (Bool × Bool × Nat)

/-- The cells of a block, left to right. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, x => (x / 2 ^ k % 2 == 1) :: bits k x
/-- The number of a word. -/
def code (l : List Bool) : Nat := l.foldl (fun a b => 2 * a + b.toNat) 0

/-- Steps inside a window: `ls` left of the head (nearest first), `rs` from the head on.  `inl`: left the window on the left,
`inr`: on the right. -/
def sim (tr : Tab) : Nat → List Bool → List Bool → Nat → Option (Bool × Nat × List Bool)
  | 0, _, _, _ => none
  | _ + 1, ls, [], q => some (true, q, ls.reverse)
  | f + 1, ls, a :: rs, q => match tr q a with
    | none => none
    | some (w, true, q') => sim tr f (w :: ls) rs q'
    | some (w, false, q') => match ls with
      | [] => some (false, q', w :: rs)
      | b :: ls => sim tr f ls (b :: w :: rs) q'

/-- Enter the block `w` with the block `b` behind: (goes right, state, left block, right block). -/
def enter (tr : Tab) (k q : Nat) (right : Bool) (b w : Nat) : Option (Bool × Nat × Nat × Nat) :=
  let r := if right then sim tr 4000 (bits k b).reverse (bits k w) q
    else match (bits k w).reverse with
      | a :: ls => sim tr 4000 ls (a :: bits k b) q
      | [] => none
  match r with
  | none => none
  | some (d, q, c) =>
    let x := code (c.take k)
    let y := code (c.drop k)
    if bits k x ++ bits k y = c then some (d, q, x, y) else none

/-- `enter`, worked out when it is first needed. -/
structure Ent where
  q : Nat
  right : Bool
  b : Nat
  w : Nat
  t : Thunk (Option (Bool × Nat × Nat × Nat))

abbrev Memo := Array Ent

def memo (tr : Tab) (k : Nat) : Memo := Array.ofFn (n := 12 * 4 ^ k) fun i =>
  let q := i.val / 4 ^ k / 2
  let r := i.val / 4 ^ k % 2 == 1
  let b := i.val / 2 ^ k % 2 ^ k
  let w := i.val % 2 ^ k
  ⟨q, r, b, w, Thunk.mk fun _ => enter tr k q r b w⟩

abbrev Side := List (Nat × Num)

/-- The head in state `q` at the border of two blocks, about to go right or left, with the block `b` behind it. -/
structure S where
  q : Nat
  right : Bool
  b : Nat
  L : Side
  R : Side
  deriving DecidableEq, Repr

@[inline] def push (a : Nat) (n : Num) : Side → Side
  | [] => if a = 0 then [] else [(a, n)]
  | (a', n') :: t => if a = a' then match n.add? n' with
      | some s => (a, s) :: t
      | none => (a, n) :: (a', n') :: t
    else (a, n) :: (a', n') :: t

@[inline] def pop : Side → Option (Nat × Side)
  | [] => some (0, [])
  | (a, ⟨1, 0⟩) :: t => some (a, t)
  | (a, ⟨c + 1, i⟩) :: t => some (a, (a, ⟨c, i⟩) :: t)
  | (_, ⟨0, _⟩) :: _ => none

@[inline] def look (k : Nat) (T : Memo) (q : Nat) (right : Bool) (b w : Nat) : Option (Bool × Nat × Nat × Nat) :=
  match T[(((2 * q + right.toNat) <<< k) + b) <<< k + w]? with
  | some e => if e.q = q ∧ e.right = right ∧ e.b = b ∧ e.w = w then e.t.get else none
  | none => none

/-- One block, or a whole run of equal blocks when the head comes out as it went in. -/
def step (k : Nat) (T : Memo) (s : S) : Option S :=
  let look (w : Nat) := look k T s.q s.right s.b w
  let side := if s.right then s.R else s.L
  let one (_ : Unit) : Option S := match pop side with
    | none => none
    | some (w, side) => match look w with
      | none => none
      | some (d, q, x, y) =>
        let L := if s.right then s.L else side
        let R := if s.right then side else s.R
        if d then some ⟨q, true, y, push x (.k 1) L, R⟩ else some ⟨q, false, x, L, push y (.k 1) R⟩
  match side with
  | (w, n) :: t => match look w with
    | some (d, q, x, y) =>
      if d = s.right ∧ q = s.q ∧ (if d then y else x) = s.b then
        if d then some { s with L := push x n s.L, R := t } else some { s with R := push y n s.R, L := t }
      else one ()
    | none => none
  | [] => match look 0 with
    | some (d, q, x, y) => if d = s.right ∧ q = s.q ∧ (if d then y else x) = s.b then none else one ()
    | none => none

section
variable (k : Nat) (T : Memo)

def sym : Nat → Nat → S → Option S
  | 0, _, _ => none
  | _, 0, s => some s
  | f + 1, p + 1, s => match step k T s with
    | none => none
    | some s' => if s.right && !s'.right then sym f p s' else sym f (p + 1) s'

def runN : Nat → S → Option S
  | 0, s => some s
  | n + 1, s => match step k T s with
    | none => none
    | some s => runN n s
end

def relS (p : Num → Num → Bool) : Side → Side → Bool
  | [], [] => true
  | (x, n) :: s, (y, m) :: t => x = y && p n m && relS p s t
  | _, _ => false

def rel (p : Num → Num → Bool) (a b : S) : Bool :=
  a.q = b.q && a.right = b.right && a.b = b.b && relS p a.L b.L && relS p a.R b.R

@[inline] def val (v : Array Nat) (i : Nat) : Nat := v.getD i 0

/-- The new `i`-th entry is `k + v j` for the `i`-th pair `(k, j)`. -/
abbrev Spec := Array (Int × Nat)

@[inline] def respec1 (v : Array Nat) (x : Int × Nat) : Option Nat :=
  if x.1 = 0 then some (val v x.2) else
  if 0 ≤ x.1 then some (x.1.toNat + val v x.2) else if x.1.natAbs ≤ val v x.2 then some (val v x.2 - x.1.natAbs) else none

def respecL (v : Array Nat) : List (Int × Nat) → Option (List Nat)
  | [] => some []
  | x :: t => match respec1 v x, respecL v t with
    | some a, some l => some (a :: l)
    | _, _ => none

def respec (sp : Spec) (v : Array Nat) : Option (Array Nat) := (respecL v sp.toList).map (·.toArray)

/-- `x` before and `y` after `respec sp`, the same for every `v`. -/
def same (sp : Spec) (x y : Num) : Bool :=
  if y.i = 0 then x.i = 0 && x.c = y.c else match sp[y.i]? with
    | some (k, j) => j = x.i && y.c + k = (x.c : Int)
    | none => false

/-- The same, where a number may also become a constant. -/
def sameAt (v : Array Nat) (sp : Spec) (x y : Num) : Bool :=
  if y.i = 0 then x.c + val v x.i = y.c else match sp[y.i]? with
    | some (k, j) => j = x.i && y.c + k = (x.c : Int)
    | none => false

def dl (d : Array Int) (i : Nat) : Int := d.getD i 0

def moved (d : Array Int) (x y : Num) : Bool := x.i = y.i && (y.c : Int) = x.c + dl d x.i

@[inline] def shift1 (t : Nat) (w : Nat) (d : Int) : Option Nat :=
  if d = 0 then some w else if 0 ≤ d then some (w + t * d.natAbs) else
    let q := t * d.natAbs; if q ≤ w then some (w - q) else none

/-- `t` rounds. -/
def shiftL (t : Nat) (d : Array Int) : Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | i, x :: l => match shift1 t x (dl d i), shiftL t d (i + 1) l with
    | some a, some l => some (a :: l)
    | _, _ => none

def shift (t : Nat) (d : Array Int) (w : Array Nat) : Option (Array Nat) :=
  if d.size ≤ w.size then (shiftL t d 0 w.toList).map (·.toArray) else none

/-- How often the round `d` fits. -/
def rounds (d : Array Int) (w : Array Nat) : Nat :=
  ((List.range d.size).foldl (init := (none : Option Nat)) fun t i =>
    let e := dl d i
    if e < 0 then let q := val w i / e.natAbs; match t with
      | none => some q
      | some t => some (if q < t then q else t)
    else t).getD 0


/-- `n` moves, new names for the counts, then a round that can be repeated. -/
structure Way where
  n : Nat
  sp : Spec
  s : S
  p : Nat
  d : Array Int

def FUEL : Nat := 100000

def Way.ok (k : Nat) (T : Memo) (a : S) (y : Way) : Bool :=
  y.sp[0]? = some (0, 0) && dl y.d 0 = 0 && match runN k T y.n a with
  | none => false
  | some b => rel (same y.sp) b y.s && match sym k T FUEL y.p y.s with
    | none => false
    | some c => rel (moved y.d) y.s c

def join : Side → Side
  | [] => []
  | (a, n) :: t => if n = .k 0 then join t else push a n (join t)

def nums (s : S) : List Num := s.L.map (·.2) ++ s.R.map (·.2)
def fill (s : S) (l : List Num) : S :=
  let rec go : Side → List Num → Side × List Num
    | [], l => ([], l)
    | (a, _) :: t, x :: l => let (t, l) := go t l; ((a, x) :: t, l)
    | _, [] => ([], [])
  let (L, l) := go s.L l
  { s with L := L, R := (go s.R l).1 }

@[specialize] def key (g : Num → UInt64) (s : S) : UInt64 :=
  let mix (h x : UInt64) : UInt64 := let h := (h ^^^ x) * (0x9E3779B97F4A7C15 : UInt64); h ^^^ (h >>> (29 : UInt64))
  let h := mix (s.q * 2 + s.right.toNat).toUInt64 s.b.toUInt64
  let h := s.L.foldl (fun h x => mix (mix h x.1.toUInt64) (g x.2)) h
  s.R.foldl (fun h x => mix (mix h x.1.toUInt64) (g x.2)) (mix h 77)
def maskKey (s : S) : UInt64 := key (fun _ => 0) s
def fullKey (s : S) : UInt64 := key (fun n => n.c.toUInt64 * 64 + n.i.toUInt64) s

def LOW : Nat := 24

def normal (s : S) (v : Array Nat) : S × Spec :=
  let (l, w) := (nums s).foldl (init := (([] : List Num), (#[(0, 0)] : Spec))) fun (l, w) n =>
    if n.i = 0 ∧ n.c < 2 * LOW then (n :: l, w) else
    let x := val v n.i
    if x < 2 * LOW ∧ x + n.c < 2 * LOW then (.k (x + n.c) :: l, w) else (⟨LOW, w.size⟩ :: l, w.push ((n.c : Int) - LOW, n.i))
  (fill s l.reverse, w)

def propose (k : Nat) (T : Memo) (s1 s : S) (p g : Nat) (v : Array Nat) : Option Way :=
  let a := nums s1
  let b := nums s
  if s1.L.length ≠ s.L.length ∨ a.length ≠ b.length then none else
  let ps := List.zip a b
  if ps.any fun (x, y) => x.i ≠ y.i then none else
  if ps.all fun (x, y) => x.c ≤ y.c then none else
  let r := ps.foldl (init := some (([] : List Num), (#[(0, 0)] : Spec), #[(0 : Int)])) fun a (x, y) => do
    let (l, w, d) ← a
    let e : Int := (y.c : Int) - x.c
    if e = 0 then
      if y.i = 0 then return (y :: l, w, d) else return (⟨y.c, w.size⟩ :: l, w.push (0, y.i), d.push 0)
    if e > 0 then return (⟨y.c, w.size⟩ :: l, w.push (0, y.i), d.push e)
    let e' := e.natAbs
    let c0 := e' + g
    if y.c + val v y.i < c0 + e' then none
    return (⟨c0, w.size⟩ :: l, w.push ((y.c : Int) - c0, y.i), d.push e)
  match r with
  | some (l, w, d) =>
    let s2 := fill s l.reverse
    match sym k T 20000 p s2 with
    | none => none
    | some s' => if rel (moved d) s2 s' then some ⟨0, w, s2, p, d⟩ else none
  | _ => none

def search (k : Nat) (T : Memo) (v : Array Nat) : Nat → S → Nat → Nat → Std.HashMap UInt64 (S × Nat) → Way
  | 0, s, n, _, _ => ⟨n, (Array.range v.size).map fun i => (0, i), s, 0, #[]⟩
  | f + 1, s, n, t, h =>
    match step k T s with
    | none => ⟨n, (Array.range v.size).map fun i => (0, i), s, 0, #[]⟩
    | some s' =>
      if s.right && !s'.right then
        let s := s'
        let key := maskKey s
        match (match h[key]? with | some (s1, t1) => propose k T s1 s (t + 1 - t1) 1 v | none => none) with
        | some y => { y with n := n + 1 }
        | none => search k T v f s (n + 1) (t + 1) ((if h.size > 400 then ({} : Std.HashMap _ _) else h).insert key (s, t + 1))
      else search k T v f s' (n + 1) t h

def Way.app (y : Way) (v : Array Nat) : Option (Array Nat) :=
  match respec y.sp v with
  | none => none
  | some w => let t := rounds y.d w; if t = 0 ∧ 0 < y.p then none else shift t y.d w

def rename (s : S) (v : Array Nat) : Option (S × Array Nat) :=
  let (s', sp) := normal s v
  if sp[0]? = some (0, 0) && rel (sameAt v sp) s s' then match respec sp v with
    | none => none
    | some w => some ({ s' with L := join s'.L, R := join s'.R }, w)
  else none

def len (v : Array Nat) : Side → Nat
  | [] => 0
  | (_, n) :: t => n.c + val v n.i + len v t

/-- A checked way from the state `a`. -/
structure Known (k : Nat) (T : Memo) where
  a : S
  y : Way
  ok : y.ok k T a = true

/-- Counts for test programs. -/
structure Stat where
  look : Nat := 0
  miss : Nat := 0
  bad : Nat := 0

/-- Blocks up to the last one that is not blank. -/
def far (k : Nat) (v : Array Nat) : Side → Nat
  | [] => 0
  | (a, n) :: t => let m := far k v t
    if 0 < m then n.c + val v n.i + m else if (bits k a).any id then n.c + val v n.i else 0

/-- Run until one side has more than `N + 1` blocks. -/
def drive (k : Nat) (T : Memo) (N : Nat) : Nat → Std.HashMap UInt64 (Known k T) → S → Array Nat → Stat → Option (S × Array Nat) × Stat
  | 0, _, _, _, x => (none, x)
  | f + 1, h, s, v, x =>
    if f % 256 = 0 && (N + 1 < far k v s.L || N + 1 < far k v s.R) then (some (s, v), x) else
    let key := fullKey s
    let old : Option (S × Array Nat) := match h[key]? with
      | some e => if e.a = s then match e.y.app v with
          | some w => rename e.y.s w
          | none => none
        else none
      | none => none
    match old with
    | some (s, v) => drive k T N f h s v { x with look := x.look + 1 }
    | none =>
      let y := search k T v 1000000 s 0 0 {}
      if ok : y.ok k T s = true then
        match y.app v with
        | some w => match rename y.s w with
          | some (s', v) => drive k T N f (h.insert key ⟨s, y, ok⟩) s' v { x with miss := x.miss + 1 }
          | none => (none, { x with bad := 1 })
        | none => (none, { x with bad := 2 })
      else (none, { x with bad := 3 })

def start : S := ⟨0, true, 0, [], []⟩

/-- The run of a machine in blocks of `k` cells comes past `N` blocks. -/
def reaches (tr : Tab) (k N : Nat) : Bool := (drive k (memo tr k) N 1000000000 {} start #[0] {}).1.isSome

end TM.Ways
