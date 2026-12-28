import Rows
import Chains
import RowOk
import Std.Data.HashMap

/-!
# Whole rounds, many letters at a time

The word is a list of pieces: bits, or many letters as one number.  The elements that read it are kept as rows of counters (`Row`) and
the irregular elements between them (`D`).  Rows read by `RowFast.read`; irregular elements read three letters at a time from a table that
fills itself.  Several rounds run side by side, each on the pieces that the round before has already written.
-/

namespace H103399.Fast

open RowFast (Row)

deriving instance Hashable for E
deriving instance Hashable for X
instance : Inhabited X := ⟨⟨.N 0, 0, [], false⟩⟩

/-- Irregular elements with their number in the table. -/
structure D where
  id : Nat
  xs : List X
  deriving Inhabited

/-- What `xs` does on `c` letters `l`: it writes `m` letters `o` and becomes `X`, `d`, `Y`; or not (`ok = false`). -/
structure Ent where
  xs : List X
  c : Nat
  l : UInt64
  ok : Bool
  m : Nat
  o : UInt64
  X : Row
  d : D
  Y : Row
  Xp : UInt64
  Yp : UInt64
  good : ok = true → m ≤ 8 ∧ o.toNat < 2 ^ m ∧ (X.n ≤ 48 → Xp.toNat = X.P) ∧ (Y.n ≤ 48 → Yp.toNat = Y.P) ∧
    ∃ a b, RC X a ∧ RC Y b ∧ Rd xs (text c l.toNat) (text m o.toNat) (a ++ d.xs ++ b)

structure App where
  xs : List X
  k : Nat
  d : D
  good : d.xs = xs ++ [ctr k]

/-- It fills itself; its entries carry their own proofs. -/
structure Tab where
  ids : Std.HashMap (List X) D := ∅
  memo : Array (Option Ent) := #[]
  app : Std.HashMap Nat App := ∅

def d0 : D := ⟨0, []⟩

/-- The number of a list of elements. -/
def intern (T : Tab) (xs : List X) : D × Tab :=
  match xs with
  | [] => (d0, T)
  | xs => match T.ids[xs]? with
    | some d => if d.xs = xs then (d, T) else (⟨0, xs⟩, T)
    | none => let d := ⟨T.ids.size + 1, xs⟩; (d, { T with ids := T.ids.insert xs d })

theorem intern_xs (T : Tab) (xs : List X) : (intern T xs).1.xs = xs := by
  unfold intern
  split
  · rfl
  · split
    · split
      · assumption
      · rfl
    · rfl

def fuel : Nat := 1000000000

theorem small_row {r : Row} {c : List X} (h : RC r c) (hn : r.n ≤ 48) : r.P.toUInt64.toNat = r.P := by
  have := RowFast.lt_le h.lt (by omega : r.n ≤ 64)
  simpa using this

/-- The entry for `xs` and `c` letters `l`. -/
def entry (T : Tab) (xs : List X) (c : Nat) (l : UInt64) : Ent × Tab :=
  let no : Ent × Tab := ({ xs, c, l, ok := false, m := 0, o := 0, X := r0, d := d0, Y := r0, Xp := 0, Yp := 0, good := by simp }, T)
  match hf : feedC fuel xs (text c l.toNat) with
  | none => no
  | some (o, ys) => match hp : parse o with
    | none => no
    | some (m, w) => if hm : m ≤ 8 then
        let a := front ys
        let b := back a.2
        let i := intern T b.1
        let X := ofList a.1
        let Y := ofList b.2
        ({ xs, c, l, ok := true, m, o := w.toUInt64, X, d := i.1, Y, Xp := X.P.toUInt64, Yp := Y.P.toUInt64, good := fun _ => by
            obtain ⟨h1, h2⟩ := parse_ok hp
            have e : w.toUInt64.toNat = w := by
              have := RowFast.lt_le h1 (by omega : m ≤ 64); simpa using this
            rw [e]
            refine ⟨hm, h1, small_row (ofList_rc _), small_row (ofList_rc _), _, _, ofList_rc _, ofList_rc _, ?_⟩
            rw [intern_xs, List.append_assoc, ← back_ok, ← front_ok, ← h2]
            exact feedC_rd hf }, i.2)
      else no

theorem entry_key (T : Tab) (xs : List X) (c : Nat) (l : UInt64) :
    (entry T xs c l).1.xs = xs ∧ (entry T xs c l).1.c = c ∧ (entry T xs c l).1.l = l := by
  unfold entry
  simp only
  split
  · simp
  · split
    · simp
    · split <;> simp

@[inline] def same (a b : List X) : Bool := withPtrEq a b (fun _ => decide (a = b)) (by intro h; simp [h])

theorem same_ok {a b : List X} (h : same a b = true) : a = b := by simpa [same, withPtrEq] using h

def ask (T : Tab) (d : D) (c : Nat) (l : UInt64) : Ent × Tab :=
  let i := d.id * 16 + ((1 <<< c.toUInt64) + l).toNat
  match T.memo.getD i none with
  | some e => if e.c == c && e.l == l && same e.xs d.xs then (e, T) else entry T d.xs c l
  | none =>
    let (e, T) := entry T d.xs c l
    let m := T.memo
    let T := { T with memo := #[] }
    let m := if m.size ≤ i then m ++ Array.replicate (i + 1024 + m.size / 2 - m.size) none else m
    (e, { T with memo := m.setIfInBounds i (some e) })

theorem ask_key (T : Tab) (d : D) (c : Nat) (l : UInt64) :
    (ask T d c l).1.xs = d.xs ∧ (ask T d c l).1.c = c ∧ (ask T d c l).1.l = l := by
  unfold ask
  simp only
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨same_ok h.2, h.1.1, h.1.2⟩
    · exact entry_key ..
  · exact entry_key ..

/-- One counter more. -/
def more (T : Tab) (d : D) (k : Nat) : D × Tab :=
  let i := d.id * 1048576 + k
  match T.app[i]? with
  | some a => if a.k == k && same a.xs d.xs then (a.d, T) else intern T (d.xs ++ [ctr k])
  | none =>
    let e := intern T (d.xs ++ [ctr k])
    (e.1, { e.2 with app := e.2.app.insert i ⟨d.xs, k, e.1, intern_xs ..⟩ })

theorem more_xs (T : Tab) (d : D) (k : Nat) : (more T d k).1.xs = d.xs ++ [ctr k] := by
  unfold more
  simp only
  split
  · split
    · rename_i a _ h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have := a.good
      rw [this, same_ok h.2, h.1]
    · exact intern_xs ..
  · exact intern_xs ..

/-- Result of irregular elements and the row behind them: the letters written, then `X`, `d`, `Y`. -/
structure Ans where
  T : Tab
  len : Nat
  o : Nat
  X : Row
  d : D
  Y : Row

@[inline] def join (ol o pl p : Nat) : Nat := if ol = 0 then p else if pl = 0 then o else o ^^^ p <<< ol

/-- Divides by `(1 + x)^c`, `c ≤ 15`. -/
@[inline] def div8 (c : UInt64) (S : UInt64) : UInt64 :=
  let S := if c &&& 8 = 0 then S else
    let y := S >>> 8; let y := y ^^^ (y >>> 8); let y := y ^^^ (y >>> 16); y ^^^ (y >>> 32)
  let S := if c &&& 4 = 0 then S else
    let y := S >>> 4; let y := y ^^^ (y >>> 4); let y := y ^^^ (y >>> 8); let y := y ^^^ (y >>> 16); y ^^^ (y >>> 32)
  let S := if c &&& 2 = 0 then S else
    let y := S >>> 2; let y := y ^^^ (y >>> 2); let y := y ^^^ (y >>> 4); let y := y ^^^ (y >>> 8); let y := y ^^^ (y >>> 16)
    y ^^^ (y >>> 32)
  if c &&& 1 = 0 then S else
    let y := S >>> 1; let y := y ^^^ (y >>> 1); let y := y ^^^ (y >>> 2); let y := y ^^^ (y >>> 4); let y := y ^^^ (y >>> 8)
    let y := y ^^^ (y >>> 16); y ^^^ (y >>> 32)

/-- A row of size at most 48 in one machine word. -/
structure Sm where
  n : UInt64
  P : UInt64

structure SmO where
  o : UInt64
  n : UInt64
  P : UInt64

/-- It reads `c ≤ 8` letters. -/
@[inline] def small (c n P l : UInt64) : SmO :=
  let q := P ^^^ (P >>> 32); let q := q ^^^ (q >>> 16); let q := (q ^^^ (q >>> 8)) &&& 255
  let r := RowFast.u8 c q n l
  let n' := n + r.E - r.Z
  ⟨r.out, n', div8 c ((P <<< r.E) ^^^ r.A ^^^ (r.B <<< n'))⟩

/-- At most 64 letters `x`.  `X` has read all of them; then come the small row `x`, `d`, the small row `y`, and `Y`, which has not read
the letters `p`. -/
structure L where
  T : Tab
  X : Row
  xn : UInt64
  xp : UInt64
  d : D
  yn : UInt64
  yp : UInt64
  pl : UInt64
  p : UInt64
  Y : Row
  ol : Nat
  o : Nat
  len : UInt64
  x : UInt64

/-- `Y` reads what waits. -/
def L.flush (s : L) : L :=
  let a := RowFast.read s.Y s.pl.toNat s.p.toNat
  { s with pl := 0, p := 0, Y := a.2, ol := s.ol + s.pl.toNat, o := join s.ol s.o s.pl.toNat a.1 }

/-- No small row before `Y`. -/
def L.spillY (s : L) : L :=
  let s := s.flush
  { s with yn := 0, yp := 0, Y := cat ⟨s.yn.toNat, s.yp.toNat⟩ s.Y }

/-- No small row behind `X`. -/
def L.spillX (s : L) : L :=
  let a := RowFast.read ⟨s.xn.toNat, s.xp.toNat⟩ s.len.toNat s.x.toNat
  { s with xn := 0, xp := 0, X := cat s.X a.2, x := a.1.toUInt64 }

/-- New counters in front of `d`. -/
def L.addX (s : L) (e : Ent) : L :=
  if e.X.n = 0 then s else
  if e.X.n + s.xn.toNat ≤ 48 then { s with xn := e.X.n.toUInt64 + s.xn, xp := (s.xp <<< e.X.n.toUInt64) ^^^ e.Xp } else
  let s := s.spillX
  if e.X.n ≤ 48 then { s with xn := e.X.n.toUInt64, xp := e.Xp } else
  let a := RowFast.read e.X s.len.toNat s.x.toNat
  { s with X := cat s.X a.2, x := a.1.toUInt64 }

/-- New counters behind `d`. -/
def L.addY (s : L) (e : Ent) : L :=
  if e.Y.n = 0 then s else
  if e.Y.n + s.yn.toNat ≤ 48 then { s with yn := e.Y.n.toUInt64 + s.yn, yp := (e.Yp <<< s.yn) ^^^ s.yp } else
  let s := s.spillY
  if e.Y.n ≤ 48 then { s with yn := e.Y.n.toUInt64, yp := e.Yp } else { s with Y := cat e.Y s.Y }

/-- The next counter joins `d`. -/
def L.take (s : L) : Option L :=
  if s.yn != 0 then
    let t := s.yp.log2
    let (d, T) := more s.T s.d (s.yn.toNat - 1 - t.toNat)
    some { s with T, d, yn := t, yp := s.yp ^^^ (1 <<< t) }
  else
    let s := s.flush
    if s.Y.n = 0 then none else
    let a := cut s.Y 32
    if a.1.n ≤ 48 then
      let P := a.1.P.toUInt64
      let t := P.log2
      let (d, T) := more s.T s.d (a.1.n - 1 - t.toNat)
      some { s with T, d, yn := t, yp := P ^^^ (1 <<< t), Y := a.2 }
    else
      let k := pop s.Y
      let (d, T) := more s.T s.d k.1
      some { s with T, d, Y := k.2 }

/-- Small rows stay small. -/
@[inline] def L.fit (s : L) : L :=
  let s := if s.xn > 48 then s.spillX else s
  if s.yn > 48 then s.spillY else s

/-- A small row, maybe none, reads `c ≤ 8` letters. -/
@[inline] def small0 (c n P l : UInt64) : SmO := if n == 0 then ⟨l, 0, 0⟩ else small c n P l

/-- `c` letters are read: `u` is what the small row in front of `d` does, `e` what `d` does. -/
@[inline] def L.eat (s : L) (c : UInt64) (u : SmO) (e : Ent) : L :=
  let m := e.m.toUInt64
  let w := small0 m s.yn s.yp e.o
  let s := { s with xn := u.n, xp := u.P, len := s.len - c, x := s.x >>> c, d := e.d,
                    yn := w.n, yp := w.P, pl := s.pl + m, p := s.p ^^^ (w.o <<< s.pl) }
  let s := if s.pl > 56 then s.flush else s
  s.addX e |>.addY e

def loop : Nat → L → Option Ans
  | 0, _ => none
  | f + 1, s =>
    if s.len = 0 then
      let s := s.spillY
      some ⟨s.T, s.ol, s.o, cat s.X ⟨s.xn.toNat, s.xp.toNat⟩, s.d, s.Y⟩
    else if s.d.xs.isEmpty then
      let s := s.spillX.spillY
      let a := RowFast.read s.Y s.len.toNat s.x.toNat
      some ⟨s.T, s.ol + s.len.toNat, join s.ol s.o s.len.toNat a.1, cat s.X a.2, s.d, r0⟩
    else
      let s := s.fit
      let c := if s.len < 3 then s.len else 3
      let u := small0 c s.xn s.xp (s.x &&& ((1 <<< c) - 1))
      let (e, T) := ask s.T s.d c.toNat u.o
      let s := { s with T }
      if e.ok then loop f (s.eat c u e)
      else match s.take with
        | none => none
        | some s => loop f s

/-- Where to cut `len > 64` letters. -/
@[inline] def half (len : Nat) : Nat := 64 <<< ((len - 1) / 64).log2

/-- Any number of letters. -/
def dfct : Nat → Tab → D → Row → Nat → Nat → Option Ans
  | 0, _, _, _, _, _ => none
  | f + 1, T, d, Y, len, x =>
    if len ≤ 64 then loop 100000 ⟨T, r0, 0, 0, d, 0, 0, 0, 0, Y, 0, 0, len.toUInt64, x.toUInt64⟩ else
    let h := half len
    let (g, r) := cut Y (2 * len + 64)
    match dfct f T d g h (RowFast.low x h) with
    | none => none
    | some a =>
      let b := RowFast.read a.X (len - h) (x >>> h)
      match dfct f a.T a.d a.Y (len - h) b.1 with
      | none => none
      | some c =>
        let o := join a.len a.o c.len c.o
        let q := RowFast.read r (a.len + c.len) o
        some ⟨c.T, a.len + c.len, q.1, cat b.2 c.X, c.d, cat c.Y q.2⟩

/-! ## Chains -/

inductive It | row (r : Row) | df (d : D)
  deriving Inhabited

/-- Chains are built from the back. -/
@[inline] def addR (c : List It) (r : Row) : List It :=
  if r.n = 0 then c else match c with
  | .row q :: t => .row (cat q r) :: t
  | c => .row r :: c

@[inline] def addD (c : List It) (d : D) : List It := if d.xs.isEmpty then c else .df d :: c

/-- A chain reads letters. -/
def chain : Tab → List It → List It → Nat → Nat → Option (Tab × List It × Nat × Nat)
  | T, [], acc, len, x => some (T, acc.reverse, len, x)
  | T, .row r :: c, acc, len, x => let a := RowFast.read r len x; chain T c (addR acc a.2) len a.1
  | T, .df d :: .row r :: c, acc, len, x => match dfct 64 T d r len x with
    | none => none
    | some a => chain a.T c (addR (addD (addR acc a.X) a.d) a.Y) a.len a.o
  | T, .df d :: c, acc, len, x => match dfct 64 T d r0 len x with
    | none => none
    | some a => chain a.T c (addR (addD (addR acc a.X) a.d) a.Y) a.len a.o

/-- Elements as rows and irregular elements; `cur` and `run` (backwards) wait: irregular ones, and counters after them. -/
def group (T : Tab) : List X → List X → List Nat → List It → Tab × List It
  | [], cur, run, acc => let (d, T) := intern T cur.reverse; (T, addR (addD acc d) (ofList run.reverse))
  | x :: t, cur, run, acc => match isCtr x with
    | some k => group T t cur (k :: run) acc
    | none =>
      if cur.isEmpty || run.length ≥ 16 then
        let (d, T) := intern T cur.reverse
        group T t [x] [] (addR (addD acc d) (ofList run.reverse))
      else group T t (x :: (run.map ctr ++ cur)) [] acc

/-- `xs` and as much of the row behind it as it takes until letters leave it. -/
def wide (f : Nat) : Nat → List X → Row → Nat → List Bool → Option (List Bool × List X × Row)
  | 0, _, _, _, _ => none
  | n + 1, xs, r, want, u =>
    let (g, r') := cut r want
    match feedC f (xs ++ (unrow g.n g).map ctr) u with
    | none => none
    | some (o, ys) =>
      if r'.n = 0 then some (o, ys, r0) else
      match parse o with
      | some (m, w) => let a := RowFast.read r' m w; some (text m a.1, ys, a.2)
      | none => wide f n xs r (4 * want) u

/-- A chain reads bits. -/
def raw : Tab → List It → List It → List Bool → Option (Tab × List It × List Bool)
  | T, [], acc, u => some (T, acc.reverse, u)
  | T, .row r :: c, acc, u => match parse u with
    | some (m, w) => let a := RowFast.read r m w; raw T c (addR acc a.2) (text m a.1)
    | none => match wide fuel 40 [] r (8 * u.length + 200) u with
      | none => none
      | some (o, ys, r') => let (T, acc) := group T ys [] [] acc; raw T c (addR acc r') o
  | T, .df d :: .row r :: c, acc, u => match wide fuel 40 d.xs r (8 * u.length + 200) u with
      | none => none
      | some (o, ys, r') => let (T, acc) := group T ys [] [] acc; raw T c (addR acc r') o
  | T, .df d :: c, acc, u => match wide fuel 40 d.xs r0 0 u with
      | none => none
      | some (o, ys, r') => let (T, acc) := group T ys [] [] acc; raw T c (addR acc r') o

/-! ## Pieces of a word -/

inductive Sg | raw (u : List Bool) | reg (len v : Nat)
  deriving Inhabited, BEq

/-- The state of a round: the table, the chain, how many letters are tried at once. -/
structure S where
  T : Tab
  c : List It
  cap : Nat
  calm : Nat

/-- `len` letters; what is written goes to `acc` (backwards). -/
def runL : Nat → S → List Sg → Nat → Nat → Option (S × List Sg)
  | 0, _, _, _, _ => none
  | f + 1, s, acc, len, v =>
    if s.c.isEmpty then some (s, .reg len v :: acc) else
    let split (s : S) :=
      let h := half len
      match runL f s acc h (RowFast.low v h) with
      | none => none
      | some (s, acc) => runL f s acc (len - h) (v >>> h)
    if len > 64 && len > s.cap then split s else
    match chain s.T s.c [] len v with
    | some (T, c, m, o) =>
      let s := if len * 2 > s.cap then (if s.calm ≥ 1 then ⟨T, c, s.cap * 2, 0⟩ else ⟨T, c, s.cap, s.calm + 1⟩) else ⟨T, c, s.cap, s.calm⟩
      some (s, if m = 0 then acc else .reg m o :: acc)
    | none =>
      if len > 64 then split { s with cap := len / 2, calm := 0 } else
      match raw s.T s.c [] (text len v) with
      | none => none
      | some (T, c, o) => some (⟨T, c, 64, 0⟩, .raw o :: acc)

/-- Bits, `64` at a time. -/
def runR : Nat → S → List Sg → List Bool → Option (S × List Sg)
  | 0, _, _, _ => none
  | f + 1, s, acc, u =>
    if u.isEmpty then some (s, acc) else
    if s.c.isEmpty then some (s, .raw u :: acc) else
    match raw s.T s.c [] (u.take 64) with
    | none => none
    | some (T, c, o) => runR f { s with T, c } (.raw o :: acc) (u.drop 64)

/-- Two neighbours each time. -/
def pairs : List (Nat × Nat) → List (Nat × Nat)
  | a :: b :: t => (a.1 + b.1, join a.1 a.2 b.1 b.2) :: pairs t
  | t => t

def joinAll : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, l => l
  | f + 1, l => match l with
    | [] => []
    | [a] => [a]
    | l => joinAll f (pairs l)

/-- The letters in `whole` become a number if there are enough of them, otherwise they stay with the bits before them, `st`. -/
def shut (n : Nat) (st whole : List Bool) (acc : List Sg) (force : Bool) : List Bool × List Sg :=
  if n ≥ 64 || (force && n > 0) then
    match parse whole.reverse with
    | some (m, v) => ([], .reg m v :: (if st.isEmpty then acc else .raw st.reverse :: acc))
    | none => (whole ++ st, acc)
  else (whole ++ st, acc)

/-- The letters in a list of bits, from the back: long runs of letters become numbers.  `st` (backwards): bits before the run `ls` of `n`
letters (backwards). -/
def scan (follow : Bool) : Nat → List Bool → List Bool → List Bool → Nat → List Bool → List Sg → List Sg
  | 0, u, st, _, _, whole, acc => .raw (st.reverse ++ (whole.reverse ++ u)) :: acc
  | f + 1, u, st, ls, n, whole, acc =>
    match u with
    | [] => let a := shut n st whole acc follow; if a.1.isEmpty then a.2 else .raw a.1.reverse :: a.2
    | false :: false :: false :: false :: t => scan follow f t st ls (n + 1) (false :: false :: false :: false :: whole) acc
    | true :: false :: true :: false :: true :: false :: true :: true :: t =>
      scan follow f t st ls (n + 1) (true :: true :: false :: true :: false :: true :: false :: true :: whole) acc
    | b :: t => let a := shut n st whole acc false; scan follow f t (b :: a.1) [] 0 [] a.2

/-- Pieces from the back: neighbours of the same kind are put together.  `rs`: numbers waiting, `u`: bits waiting. -/
def tidy : List Sg → List (Nat × Nat) → List (List Bool) → List Sg → List Sg
  | [], rs, us, acc => fin rs us acc
  | .reg m v :: t, rs, us, acc =>
    if us.isEmpty then tidy t ((m, v) :: rs) [] acc else tidy t [(m, v)] [] (fin [] us acc)
  | .raw u :: t, rs, us, acc =>
    if rs.isEmpty then tidy t [] (u :: us) acc else tidy t [] [u] (fin rs [] acc)
where
  fin (rs : List (Nat × Nat)) (us : List (List Bool)) (acc : List Sg) : List Sg :=
    if us.isEmpty then (joinAll 64 rs).map (fun a => .reg a.1 a.2) ++ acc else
    let u := us.flatten
    let follow := match acc with | .reg _ _ :: _ => true | _ => false
    (scan follow (u.length + 1) u [] [] 0 [] []).reverse ++ acc

/-- The word as a stream: its pieces, and what comes later. -/
inductive Str | nil | bad | cons (g : List Sg) (t : Task Str)
  deriving Inhabited

/-- Zeros at the end go away. -/
def trim : List Sg → List Sg
  | .reg m v :: t => if v = 0 then trim t else .reg (min m (v.log2 + 1)) v :: t
  | .raw u :: t => let w := (u.reverse.dropWhile (!·)).reverse; if w.isEmpty then trim t else .raw w :: t
  | [] => []

/-- Blank tape until the chain is empty. -/
def tailZ : Nat → S → List Sg → Nat → Option (List Sg)
  | 0, _, _, _ => none
  | f + 1, s, acc, k =>
    if s.c.isEmpty then some acc else
    match runL 200 s acc k 0 with
    | none => none
    | some (s, acc) => tailZ f s acc (2 * k)

def runG (s : S) (acc : List Sg) : List Sg → Option (S × List Sg)
  | [] => some (s, acc)
  | .reg m v :: t => match runL 200 s acc m v with
    | none => none
    | some (s, acc) => runG s acc t
  | .raw u :: t => match runR (u.length + 1) s acc u with
    | none => none
    | some (s, acc) => runG s acc t

/-- Pieces that wait to be put together with the next ones: the last, if it is short. -/
def hold (l : List Sg) : List Sg × List Sg :=
  match l.reverse with
  | .reg m v :: t => if m < 65536 then ([.reg m v], t.reverse) else ([], l)
  | .raw u :: t => ([.raw u], t.reverse)
  | [] => ([], [])

/-- The irregular elements of a chain put into another table. -/
def again : Tab → List It → Tab × List It
  | T, [] => (T, [])
  | T, .row r :: t => let a := again T t; (a.1, .row r :: a.2)
  | T, .df d :: t => let i := intern T d.xs; let a := again i.2 t; (a.1, .df i.1 :: a.2)

/-- A table that has become large is thrown away: it would fill the memory in a long run. -/
def fresh (s : S) : S := if s.T.ids.size < 16384 then s else let a := again {} s.c; { s with T := a.1, c := a.2 }

/-- One round. -/
def go : Nat → S → List Sg → Str → Str
  | 0, _, _, _ => .bad
  | _ + 1, _, _, .bad => .bad
  | _ + 1, s, acc, .nil => match tailZ 60 s acc 64 with
    | none => .bad
    | some acc => .cons (tidy (trim acc) [] [] []) (Task.pure .nil)
  | f + 1, s, acc, .cons g t => match runG s acc g with
    | none => .bad
    | some (s, acc) =>
      let a := hold (tidy acc [] [] [])
      let s := fresh s
      .cons a.2 (t.map fun u => go f s a.1.reverse u)

def start (T : Tab) : S := let (d, T) := intern T [x0]; ⟨T, [.df d], 64, 0⟩

def round (w : Str) : Str := go 1000000000 (start {}) [.raw [false]] w

def iter : Nat → Str → Str
  | 0, w => w
  | n + 1, w => iter n (round w)

/-- The pieces of a stream, `none` if a round failed. -/
def collect : Nat → Str → List (List Sg) → Option (List (List Sg))
  | 0, _, _ => none
  | _ + 1, .nil, acc => some acc.reverse
  | _ + 1, .bad, _ => none
  | f + 1, .cons g t, acc => collect f t.get (g :: acc)

def ofPieces : List (List Sg) → Str
  | [] => .nil
  | g :: t => .cons g (Task.pure (ofPieces t))

end H103399.Fast
