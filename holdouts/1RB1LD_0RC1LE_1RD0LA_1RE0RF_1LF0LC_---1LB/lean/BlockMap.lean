import Machine
import Std.Data.HashMap

/-!
# A fast run of the block map that remembers its loops

The tape is a list of blocks, as in `py/list_map.py` (rules first found by DeepMind, proved again in `BlockRules.lean`).  Here a run of equal
blocks is one entry, and a number is `c + v i`: a small known part `c` and a large number `v i` that the moves never look at.  So one run of moves
holds for all large numbers at once.

* `search` (not verified) runs on until the same form comes back with other numbers, and proposes a `Way`: `n` moves, new names for the
  numbers, then a round of `p` turns that changes the numbers by `d`.
* `Way.ok` checks it: the moves are run with the large numbers left open.
* `Way.app` takes as many rounds as fit, with one division and one multiplication for each number that changes.
* `drive` keeps the checked ways in a table.  The same few thousand forms come back all the time, so nearly every jump is a look-up.

`BlockRun.lean` proves that what `drive` reaches, the machine reaches.
-/

namespace H180047.BlockMap

open TM

/-! ## Numbers and states -/

/-- The number `c + v i`; index 0 is for constants (`v 0 = 0`). -/
structure Num where
  c : Nat
  i : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The four states in which the tape is read: D and C moving right, F and C moving left. -/
inductive M where
  | D | C | F | L
  deriving DecidableEq, Repr

/-- A state: the ones `1^b` at the head, the block `0^z 1^(c+3)` right of it, and the runs `(a, n)`, `(z, c, n)` of `n` equal blocks,
`0 1^(a+1)` on the left and `0 0^z 1^(c+3)` on the right, nearest first. -/
structure S where
  m : M
  b : Num
  cur : Option (Nat × Num)
  L : List (Num × Num)
  R : List (Nat × Num × Num)
  deriving DecidableEq, Repr

@[inline] def Num.k (c : Nat) : Num := ⟨c, 0⟩
@[inline] def Num.up (n : Num) (k : Nat) : Num := ⟨n.c + k, n.i⟩

/-- The sum, when one of the two is a constant. -/
@[inline] def Num.add? (x y : Num) : Option Num := if x.i = 0 then some ⟨x.c + y.c, y.i⟩ else if y.i = 0 then some ⟨x.c + y.c, x.i⟩ else none

@[inline] def pushL (a n : Num) : List (Num × Num) → List (Num × Num)
  | [] => [(a, n)]
  | (a', n') :: t => if a = a' then match n.add? n' with
      | some s => (a, s) :: t
      | none => (a, n) :: (a', n') :: t
    else (a, n) :: (a', n') :: t

@[inline] def pushR (z : Nat) (c n : Num) : List (Nat × Num × Num) → List (Nat × Num × Num)
  | [] => [(z, c, n)]
  | (z', c', n') :: t => if z = z' ∧ c = c' then match n.add? n' with
      | some s => (z, c, s) :: t
      | none => (z, c, n) :: (z', c', n') :: t
    else (z, c, n) :: (z', c', n') :: t

/-- `some none`: the list is empty; `none`: it is not known whether another copy is there. -/
def popL : List (Num × Num) → Option (Option (Num × List (Num × Num)))
  | [] => some none
  | (_, ⟨0, 0⟩) :: t => popL t
  | (a, ⟨1, 0⟩) :: t => some (some (a, t))
  | (a, ⟨c + 1, i⟩) :: t => some (some (a, (a, ⟨c, i⟩) :: t))
  | (_, ⟨0, _⟩) :: _ => none

def popR : List (Nat × Num × Num) → Option (Option ((Nat × Num) × List (Nat × Num × Num)))
  | [] => some none
  | (_, _, ⟨0, 0⟩) :: t => popR t
  | (z, a, ⟨1, 0⟩) :: t => some (some ((z, a), t))
  | (z, a, ⟨c + 1, i⟩) :: t => some (some ((z, a), (z, a, ⟨c, i⟩) :: t))
  | (_, _, ⟨0, _⟩) :: _ => none

/-- The next block on the right. -/
@[inline] def pull (m : M) (b : Num) (L : List (Num × Num)) (R : List (Nat × Num × Num)) : Option S :=
  match popR R with
  | none => none
  | some none => some ⟨m, b, none, L, []⟩
  | some (some ((z, c), R)) => some ⟨m, b, some (z + 1, c), L, R⟩

/-- One move of the block map; `none`: a halt, or a number has to be known better. -/
def step (s : S) : Option S :=
  match s with
  | ⟨.C, b, cur, L, R⟩ =>
    match cur with
    | some (0, c) => match b.add? (c.up 3) with
      | some b => pull .C b L R
      | none => none
    | some (z + 1, c) => match b with
      | ⟨x + 1, i⟩ => some ⟨.D, .k 1, some (z, c), pushL ⟨x, i⟩ (.k 1) L, R⟩
      | _ => none
    | none => match b with
      | ⟨x + 1, i⟩ => some ⟨.D, .k 1, none, pushL ⟨x, i⟩ (.k 1) L, []⟩
      | _ => none
  | ⟨.D, b, cur, L, R⟩ =>
    match cur with
    | some (0, c) =>
      match R with
      | (0, c', n) :: R' =>
        if b = .k 1 ∧ c = c' then some ⟨.D, b, cur, pushL (c.up 2) n L, R'⟩
        else match b.add? (c.up 2) with
          | some b => pull .C b L R
          | none => none
      | _ => match b.add? (c.up 2) with
        | some b => pull .C b L R
        | none => none
    | some (1, c) => match c with
      | ⟨x + 1, i⟩ => some ⟨.L, b.up 1, some (1, ⟨x, i⟩), L, R⟩
      | _ => none
    | some (2, c) => some ⟨.F, b.up 1, some (0, c.up 1), L, R⟩
    | some (z + 3, c) =>
      if b = .k 1 then match popL L with
        | some (some (a, L)) => some ⟨.F, a.up 1, some (0, .k 1), L, pushR z c (.k 1) R⟩
        | _ => none
      else none
    | none =>
      if b = .k 1 then match popL L with
        | some (some (a, L)) => some ⟨.F, a.up 1, some (0, .k 1), L, []⟩
        | _ => none
      else none
  | ⟨.F, b, cur, L, R⟩ =>
    match cur with
    | some (0, c) =>
      let slow : Option S := match b with
        | ⟨x + 3, i⟩ => some ⟨.L, ⟨x, i⟩, some (1, c.up 2), L, R⟩
        | ⟨2, 0⟩ => match popL L with
          | some (some (a, L)) => some ⟨.F, a.up 1, some (0, c.up 3), L, R⟩
          | _ => none
        | ⟨1, 0⟩ => match popL L with
          | some (some (a, L)) => some ⟨.C, a.up 1, some (0, c.up 1), L, R⟩
          | some none => some ⟨.C, .k 1, some (0, c), [], R⟩
          | none => none
        | _ => none
      match L with
      | (a, n) :: L' =>
        if b = .k 5 ∧ c = .k 1 ∧ a = .k 5 then some ⟨.F, b, cur, L', pushR 0 (.k 3) n R⟩ else slow
      | _ => slow
    | _ => none
  | ⟨.L, b, cur, L, R⟩ =>
    match cur with
    | some (z + 1, c) =>
      match b with
      | ⟨x + 3, i⟩ => some ⟨.C, ⟨x + 1, i⟩, some (z + 2, c), L, R⟩
      | ⟨2, 0⟩ => match popL L with
        | some (some (a, L)) => some ⟨.L, a.up 2, some (z + 3, c), L, R⟩
        | some none => some ⟨.L, .k 1, some (z + 3, c), [], R⟩
        | none => none
      | ⟨1, 0⟩ => match popL L with
        | some (some (a, L)) => some ⟨.C, a.up 2, some (z + 1, c), L, R⟩
        | some none => some ⟨.C, .k 1, some (z + 1, c), [], R⟩
        | none => none
      | ⟨0, 0⟩ => match popL L with
        | some (some (a, L)) => some ⟨.D, a.up 2, some (z + 1, c), L, R⟩
        | some none => some ⟨.D, .k 1, some (z + 1, c), [], R⟩
        | none => none
      | _ => none
    | _ => none

/-- Where the head turns back on the right. -/
@[inline] def turn (s : S) : Bool :=
  match s.m, s.cur with
  | .D, none => true
  | .D, some (_ + 2, _) => true
  | _, _ => false

/-- `p` turns. -/
def sym : Nat → Nat → S → Option S
  | 0, _, _ => none
  | _, 0, s => some s
  | f + 1, p + 1, s => match step s with
    | none => none
    | some s' => if turn s' then sym f p s' else sym f (p + 1) s'

/-- `n` moves. -/
def runN : Nat → S → Option S
  | 0, s => some s
  | n + 1, s => match step s with
    | none => none
    | some s => runN n s

/-! ## Changing the numbers -/

/-- `a` and `b` have the same form, and `p` holds for the numbers at the same places. -/
def rel (p : Num → Num → Bool) (a b : S) : Bool :=
  a.m = b.m && p a.b b.b && relC a.cur b.cur && relL a.L b.L && relR a.R b.R
where
  relC : Option (Nat × Num) → Option (Nat × Num) → Bool
    | none, none => true
    | some (z, x), some (z', y) => z = z' && p x y
    | _, _ => false
  relL : List (Num × Num) → List (Num × Num) → Bool
    | [], [] => true
    | (x, n) :: s, (y, m) :: t => p x y && p n m && relL s t
    | _, _ => false
  relR : List (Nat × Num × Num) → List (Nat × Num × Num) → Bool
    | [], [] => true
    | (z, x, n) :: s, (z', y, m) :: t => z = z' && p x y && p n m && relR s t
    | _, _ => false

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

/-- What is known from one form of the state on: `n` moves, new names for the numbers, then a round that can be repeated. -/
structure Way where
  n : Nat
  sp : Spec
  s : S
  p : Nat
  d : Array Int

def FUEL : Nat := 1000000

def Way.ok (a : S) (y : Way) : Bool :=
  y.sp[0]? = some (0, 0) && dl y.d 0 = 0 && match runN y.n a with
  | none => false
  | some b => rel (same y.sp) b y.s && match sym FUEL y.p y.s with
    | none => false
    | some c => rel (moved y.d) y.s c

/-- Runs with copies of the same block are joined, empty ones dropped. -/
def joinL : List (Num × Num) → List (Num × Num)
  | [] => []
  | (a, n) :: t => if n = .k 0 then joinL t else pushL a n (joinL t)
def joinR : List (Nat × Num × Num) → List (Nat × Num × Num)
  | [] => []
  | (z, a, n) :: t => if n = .k 0 then joinR t else pushR z a n (joinR t)

/-! ## Unverified choices -/

/-- The numbers of a state, in a fixed order. -/
def nums (s : S) : List Num :=
  s.b :: ((match s.cur with | some (_, c) => [c] | none => []) ++ (s.L.flatMap fun x => [x.1, x.2]) ++ (s.R.flatMap fun x => [x.2.1, x.2.2]))

/-- The same state with other numbers. -/
def fill (s : S) (l : List Num) : S :=
  let take (l : List Num) : Num × List Num := match l with | x :: t => (x, t) | [] => (.k 0, [])
  let (b, l) := take l
  let (cur, l) := match s.cur with | some (z, _) => let (c, l) := take l; (some (z, c), l) | none => (none, l)
  let rec goL : List (Num × Num) → List Num → List (Num × Num) × List Num
    | [], l => ([], l)
    | _ :: t, x :: y :: l => let (t, l) := goL t l; ((x, y) :: t, l)
    | _ :: _, l => ([], l)
  let rec goR : List (Nat × Num × Num) → List Num → List (Nat × Num × Num)
    | (z, _) :: t, x :: y :: l => (z, x, y) :: goR t l
    | _, _ => []
  let (L, l) := goL s.L l
  ⟨s.m, b, cur, L, goR s.R l⟩

@[inline] def mask (n : Num) : UInt64 := if n.i = 0 ∧ n.c ≤ 30 then n.c.toUInt64 else 99
@[inline] def full (n : Num) : UInt64 := n.c.toUInt64 * 64 + n.i.toUInt64

@[specialize] def key (f g : Num → UInt64) (s : S) : UInt64 :=
  let mix (h x : UInt64) : UInt64 := let h := (h ^^^ x) * (0x9E3779B97F4A7C15 : UInt64); h ^^^ (h >>> (29 : UInt64))
  let h := match s.cur with | some (z, c) => mix (z.toUInt64 + 7) (f c) | none => 3
  let h := mix h (f s.b + (match s.m with | .D => 0 | .C => 1000 | .F => 2000 | .L => 3000))
  let h := s.L.foldl (fun h x => mix (mix h (f x.1)) (g x.2)) h
  s.R.foldl (fun h x => mix (mix (mix h (x.1.toUInt64 + 1000)) (f x.2.1)) (g x.2.2)) (mix h 77)

def maskKey (s : S) : UInt64 := key mask (fun _ => 0) s
def fullKey (s : S) : UInt64 := key full full s

/-- Values under 64 as constants, others with constant part 32. -/
def normal (s : S) (v : Array Nat) : S × Spec :=
  let (l, w) := (nums s).foldl (init := (([] : List Num), (#[(0, 0)] : Spec))) fun (l, w) n =>
    if n.i = 0 ∧ n.c < 64 then (n :: l, w) else
    let x := val v n.i
    if x < 64 ∧ x + n.c < 64 then (.k (x + n.c) :: l, w) else (⟨32, w.size⟩ :: l, w.push ((n.c : Int) - 32, n.i))
  (fill s l.reverse, w)

/-- A round found: the state `s1` came `p` turns before `s`. -/
def propose (s1 s : S) (p g : Nat) (v : Array Nat) : Option Way :=
  let a := nums s1
  let b := nums s
  if a.length ≠ b.length then none else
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
    match sym 100000 p s2 with
    | none => none
    | some s' => if rel (moved d) s2 s' then some ⟨0, w, s2, p, d⟩ else none
  | _ => none

/-- Run on until a round is found or the numbers have to be written anew. -/
def search (v : Array Nat) : Nat → S → Nat → Nat → Std.HashMap UInt64 (S × Nat) → Way
  | 0, s, n, _, _ => ⟨n, (Array.range v.size).map fun i => (0, i), s, 0, #[]⟩
  | f + 1, s, n, t, h =>
    match step s with
    | none => ⟨n, (Array.range v.size).map fun i => (0, i), s, 0, #[]⟩
    | some s =>
      if turn s then
        let k := maskKey s
        match (match h[k]? with | some (s1, t1) => propose s1 s (t + 1 - t1) 1 v | none => none) with
        | some y => { y with n := n + 1 }
        | none => search v f s (n + 1) (t + 1) ((if h.size > 400 then ({} : Std.HashMap _ _) else h).insert k (s, t + 1))
      else search v f s (n + 1) t h

/-! ## The run -/

/-- `t` rounds of a way from the numbers `v`. -/
def Way.app (y : Way) (v : Array Nat) : Option (Array Nat) :=
  match respec y.sp v with
  | none => none
  | some w => let t := rounds y.d w; if t = 0 ∧ 0 < y.p then none else shift t y.d w

/-- New names for the numbers, checked. -/
def rename (s : S) (v : Array Nat) : Option (S × Array Nat) :=
  let (s', sp) := normal s v
  if sp[0]? = some (0, 0) && rel (sameAt v sp) s s' then match respec sp v with
    | none => none
    | some w => some ({ s' with L := joinL s'.L, R := joinR s'.R }, w)
  else none

/-- A checked way from the state `a`. -/
structure Known where
  a : S
  y : Way
  ok : y.ok a = true

/-- Counts for the test program: jumps by look-up, new ways, reason of a failure. -/
structure Stat where
  look : Nat := 0
  miss : Nat := 0
  bad : Nat := 0

/-- The cells of the runs on the right. -/
def lenR (v : Array Nat) : List (Nat × Num × Num) → Nat
  | [] => 0
  | (z, c, n) :: t => (n.c + val v n.i) * (z + c.c + val v c.i + 4) + lenR v t

/-- Run until the right side has more than `T` cells. -/
def drive (T : Nat) : Nat → Std.HashMap UInt64 Known → S → Array Nat → Stat → Option (S × Array Nat) × Stat
  | 0, _, _, _, x => (none, x)
  | f + 1, h, s, v, x =>
    if f % 256 = 0 && s.cur.isSome && T < lenR v s.R then (some (s, v), x) else
    let k := fullKey s
    let old : Option (S × Array Nat) := match h[k]? with
      | some e => if e.a = s then match e.y.app v with
          | some w => rename e.y.s w
          | none => none
        else none
      | none => none
    match old with
    | some (s, v) => drive T f h s v { x with look := x.look + 1 }
    | none =>
      let y := search v 1000000 s 0 0 {}
      if ok : y.ok s = true then
        match y.app v with
        | some w => match rename y.s w with
          | some (s', v) => drive T f (h.insert k ⟨s, y, ok⟩) s' v { x with miss := x.miss + 1 }
          | none => (none, { x with bad := 1 })
        | none => (none, { x with bad := 2 })
      else (none, { x with bad := 3 })

/-- The tape `1 0 1` with the head in state D behind it, three steps from blank tape. -/
def start : S := ⟨.D, .k 1, none, [(.k 0, .k 1)], []⟩

end H180047.BlockMap
