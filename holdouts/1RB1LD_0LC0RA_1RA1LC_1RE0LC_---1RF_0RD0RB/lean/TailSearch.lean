/-! The search: claims about the right part of the tape, followed pass by pass until every new claim is covered by an old one.

A claim `(M, rs, loss)` is about the tapes whose runs, read from the regular tail to the left, are `rs`, then a run with its length in
the set `M` (a bit mask), then anything; `loss` is the largest number of copies of `10` that the tail can have lost on the way.
This file has the program only and imports nothing, so that it can be compiled alone (`check_never.sh`); the proofs about it are in
`TailPass.lean`, `TailSettle.lean` and `TailClosed.lean`. -/

namespace H726.Tail

/-- The head goes right with `p` ones pending over the runs `qs`, which are followed by the regular tail. Result: the runs left of the
place where it turns back (or left of the tail), the runs right of it, and the number of copies of `10` lost by the tail. -/
def rd (p : Nat) (ls : List Nat) : List Nat → List Nat × List Nat × Nat
  | [] => (p :: ls, [], 0)
  | 0 :: qs => (p :: ls, qs, 0)
  | 1 :: qs => rd 1 (p :: ls) qs
  | [2] => ((p + 4) :: ls, [], 1)
  | 2 :: 0 :: qs => ((p + 4) :: ls, qs, 0)
  | 2 :: (r + 1) :: qs => rd (p + 4) ls (r :: qs)
  | 3 :: qs => rd (p + 4) ls qs
  | (r + 4) :: qs => rd 0 ((p + 2) :: ls) ((r + 1) :: qs)
  termination_by qs => qs.sum + qs.length
  decreasing_by all_goals (simp only [List.sum_cons, List.length_cons]; omega)

/-- The run lengths 0 to 21. -/
def ALL : Nat := 4194303

/-- `2 ^ r` for a run length `r`, from a table (0 beyond it). -/
def pows : Array Nat := #[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152]
def bit (r : Nat) : Nat := pows.getD r 0

/-- No claim may have a larger loss. -/
def maxLoss : Nat := 62

/-- Runs of length 1 next to the tail belong to the tail: each one is a copy won. -/
def foldTail : List Nat → Nat → List Nat × Nat
  | 1 :: ls, l + 1 => foldTail ls l
  | ls, l => (ls, l)

/-- The pass of the head over `qs` when it arrives with an unknown number `p` of ones pending: the runs it writes before the
first one it closes, the number `a` for which that first one has length `p + a`, and the rest as in `rd`. -/
def srd (a : Nat) : List Nat → List Nat × Nat × List Nat × Nat
  | [] => ([], a, [], 0)
  | 0 :: qs => ([], a, qs, 0)
  | 1 :: qs => match rd 1 [] qs with | (out, rest, lost) => (out, a, rest, lost)
  | [2] => ([], a + 4, [], 1)
  | 2 :: 0 :: qs => ([], a + 4, qs, 0)
  | 2 :: (r + 1) :: qs => srd (a + 4) (r :: qs)
  | 3 :: qs => srd (a + 4) qs
  | (r + 4) :: qs => match rd 0 [] ((r + 1) :: qs) with | (out, rest, lost) => (out, a + 2, rest, lost)
  termination_by qs => qs.sum + qs.length
  decreasing_by all_goals (simp only [List.sum_cons, List.length_cons]; omega)

inductive Pre where
  | drop
  | fail
  | go (M : Nat) (ls qs : List Nat) (l : Nat)

/-- After a pass: fold the tail, compare the loss with its limits. -/
@[inline] def after (M : Nat) (x : List Nat × List Nat × Nat) (l : Nat) : Pre :=
  match x with
  | (ls, qs, lost) =>
    match qs with
    | [] => match foldTail ls (l + lost) with
      | (ls, l) => if l = 0 then .drop else if l > maxLoss then .fail else .go M ls [] l
    | q :: qs => if l + lost = 0 then .drop else if l + lost > maxLoss then .fail else .go M ls (q :: qs) (l + lost)

/-- The head arrives from the unknown part with `p` ones pending, `p` in the set `P`, and reads `qs`. -/
def enter (P : Nat) (qs : List Nat) (l : Nat) : Pre :=
  match srd 0 qs with
  | (out, a, rest, lost) =>
    let M := (P * bit a) &&& ALL
    if M = 0 then .drop else after M (out, rest, lost) l

/-! ### Packed claims -/

/-- A claim with its runs packed as digits to base 32, the first run in the highest digit of the last word used. -/
structure PC where
  M : Nat
  l : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def digits (w : Nat) (acc : List Nat) : List Nat :=
  if h : w = 0 then acc else digits (w / 32) (w % 32 :: acc)
  termination_by w
  decreasing_by omega

/-- The runs packed in four words; the last one is the lowest digit of `a`. -/
def runs (a b c d : Nat) : List Nat := digits d (digits c (digits b (digits a [])))

/-- One more run is added; `none` if there is no room. -/
@[inline] def push (a b c d r : Nat) (none : Unit → α) (some : Nat → Nat → Nat → Nat → α) : α :=
  if r = 0 ∨ 32 ≤ r then none () else
  if a >>> 55 = 0 then some (a * 32 + r) b c d else if d = 0 then some r a b c else none ()

inductive Out where
  | drop
  | fail
  | keep (x : PC)

/-- Pack the runs `qs` after those that are packed already. -/
def pack (M l : Nat) : List Nat → Nat → Nat → Nat → Nat → Out
  | [], a, b, c, d => .keep ⟨M, l, a, b, c, d⟩
  | q :: qs, a, b, c, d => push a b c d q (fun _ => .fail) fun a b c d => pack M l qs a b c d

/-- Pack at most 48 runs: a longer row is cut, and the first run that is cut off is kept as the set `M`. -/
def packTop (M l : Nat) (qs : List Nat) : Out :=
  let n := qs.length
  if n ≤ 48 then pack M l qs 0 0 0 0 else
    match qs.drop (n - 49) with
    | [] => .fail
    | q :: qs => pack (bit q) l qs 0 0 0 0

/-- The head goes left over `ls` and turns at every empty run, until it leaves the known part. -/
def settle : Nat → Nat → List Nat → List Nat → Nat → Out
  | 0, _, _, _, _ => .fail
  | f + 1, M, ls, qs, l =>
    match ls with
    | [] => packTop M l qs
    | [0] => match enter (M * 4) qs l with
      | .drop => .drop
      | .fail => .fail
      | .go M ls qs l => settle f M ls qs l
    | 0 :: q :: ls => match after M (rd (q + 2) ls qs) l with
      | .drop => .drop
      | .fail => .fail
      | .go M ls qs l => settle f M ls qs l
    | (r + 1) :: ls => if r + 1 ≥ 22 then .drop else settle f M ls ((r + 1) :: qs) l

def fuel : Nat := 1000000000

@[inline] def ofPre : Pre → Out
  | .drop => .drop
  | .fail => .fail
  | .go M ls qs l => settle fuel M ls qs l

/-- Pending ones with which the head can arrive: 1 to 21, or 4 to 21 after a borrow. -/
def P0 : Nat := 4194302
def P1 : Nat := 4194288

/-- What the claim's tapes can be when a pass has read their known part. -/
def succM (M : Nat) (qs : List Nat) (l : Nat) : Nat → List Out
  | 0 => if M.testBit 0 then [ofPre (enter (ALL * 4) qs l)] else []
  | m + 1 => if M.testBit (m + 1) then
      ofPre (enter P0 ((m + 1) :: qs) l) :: ofPre (enter P1 (m :: qs) l) :: succM M qs l m else succM M qs l m

def succ (x : PC) : List Out :=
  let rs := runs x.a x.b x.c x.d
  if rs.all (fun r => decide (1 ≤ r)) && decide (x.l ≤ maxLoss) then succM x.M rs.reverse x.l 21 else [.fail]

/-! ### The table -/

structure Tab where
  h : Array Nat
  a : Array Nat
  b : Array Nat
  c : Array Nat
  d : Array Nat

def headM (h : Nat) : Nat := h &&& ALL
def headL (h : Nat) : Nat := (h >>> 22) &&& 63

/-- The claim in place `i` of the table. -/
def Tab.at (t : Tab) (i : Nat) : PC := ⟨headM t.h[i]!, headL t.h[i]!, t.a[i]!, t.b[i]!, t.c[i]!, t.d[i]!⟩

/-- Hash of a list of runs, one run more. It has no influence on correctness. -/
@[inline] def mix (h : UInt64) (r : Nat) : UInt64 :=
  let h := (h ^^^ (r + 1).toUInt64) * 0xbf58476d1ce4e5b9
  let h := h ^^^ (h >>> 29)
  let h := h * 0x94d049bb133111eb
  h ^^^ (h >>> 32)

/-- Number of bits of a place in the table. -/
abbrev Bits := UInt64

@[inline] def place (s : Bits) (h : UInt64) : Nat := (((h * 0x9e3779b97f4a7c15) >>> (64 - s)) &&& 0xfffffffffffffff8).toNat
@[inline] def tagOf (h : UInt64) : Nat := ((h * 0x9e3779b97f4a7c15) &&& 0x7ffffffff).toNat

/-- Is the claim `(M, runs a b c d, l)` covered by one of the `k` places from `i` on? -/
def probe (t : Tab) (tag M l a b c d : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, i =>
    let h := t.h[i]!
    if h = 0 then false
    else if h >>> 28 = tag ∧ l ≤ headL h ∧ headM h &&& M = M ∧ t.a[i]! = a ∧ t.b[i]! = b ∧ t.c[i]! = c ∧ t.d[i]! = d then true
    else probe t tag M l a b c d k (i + 1)

/-- Is the claim covered by a claim in the table about its first runs? `w x y z` are the packed runs that are left (the next one is the
lowest digit of `w`), and `a b c d` the packed runs before them. -/
def covered (t : Tab) (s : Bits) (M l : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → UInt64 → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | f + 1, w, x, y, z, a, b, c, d, h =>
    if w = 0 then
      if x = 0 ∧ y = 0 ∧ z = 0 then probe t (tagOf h) M l a b c d 8 (place s h) else covered t s M l f x y z 0 a b c d h
    else
      let r := w % 32
      if probe t (tagOf h) (bit r) l a b c d 8 (place s h) then true
      else push a b c d r (fun _ => false) fun a b c d => covered t s M l f (w / 32) x y z a b c d (mix h r)

/-- Forget all but the first runs: `want` cells of the tape are kept. -/
def cut (M l : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → UInt64 → Option (PC × UInt64)
  | 0, _, _, _, _, _, _, _, _, _, _ => none
  | f + 1, want, w, x, y, z, a, b, c, d, h =>
    if w = 0 then
      if x = 0 ∧ y = 0 ∧ z = 0 then some (⟨M, l, a, b, c, d⟩, h) else cut M l f want x y z 0 a b c d h
    else
      let r := w % 32
      if want ≤ r + 1 then some (⟨bit r, l, a, b, c, d⟩, h)
      else push a b c d r (fun _ => none) fun a b c d => cut M l f (want - (r + 1)) (w / 32) x y z a b c d (mix h r)

/-- First free one of `k` places from `i` on. -/
def free (t : Tab) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, i => if t.h[i]! = 0 then some i else free t k (i + 1)

def Tab.set (t : Tab) (i hd : Nat) (x : PC) : Tab :=
  match t with
  | ⟨h, a, b, c, d⟩ => ⟨h.set! i hd, a.set! i x.a, b.set! i x.b, c.set! i x.c, d.set! i x.d⟩

/-- Write the claim into the table, over another one if there is no free place. -/
def put (t : Tab) (s : Bits) (x : PC) (h : UInt64) : Tab :=
  let i := place s h
  let hd := tagOf h * 268435456 + x.l * 4194304 + x.M
  if headM hd = x.M ∧ headL hd = x.l then
    match free t 8 i with
    | some j => t.set j hd x
    | none => t.set (i + (tagOf h) % 8) hd x
  else t

/-- The parameters: bits of the table, cells kept at loss 0, cells more per copy lost. -/
structure Par where
  s : Bits
  K : Nat
  SL : Nat

/-- Treat the outcomes: a claim that is not covered goes on the stack and into the table. -/
def absorb (P : Par) : List Out → List PC → Tab → Nat → Option (List PC × Tab × Nat)
  | [], st, t, n => some (st, t, n)
  | .drop :: os, st, t, n => absorb P os st t n
  | .fail :: _, _, _, _ => none
  | .keep y :: os, st, t, n =>
    if covered t P.s y.M y.l 100 y.a y.b y.c y.d 0 0 0 0 77 then absorb P os st t n
    else match cut y.M y.l 100 (P.K + P.SL * y.l) y.a y.b y.c y.d 0 0 0 0 77 with
      | none => none
      | some (x, h) => absorb P os (x :: st) (put t P.s x h) (n + 1)

def absorbAll (P : Par) : List (List Out) → List PC → Tab → Nat → Option (List PC × Tab × Nat)
  | [], st, t, n => some (st, t, n)
  | os :: oss, st, t, n => match absorb P os st t n with
    | none => none
    | some (st, t, n) => absorbAll P oss st t n

/-- The successors of a list of claims, computed in parallel in pieces of `k`. -/
def tasks (k : Nat) : Nat → List PC → List (Task (List (List Out)))
  | 0, xs => [Task.spawn fun _ => xs.map succ]
  | f + 1, xs => match xs with
    | [] => []
    | x :: xs' => let p := (x :: xs').splitAt k; Task.spawn (fun _ => p.1.map succ) :: tasks k f p.2

def absorbTasks (P : Par) : List (Task (List (List Out))) → List PC → Tab → Nat → Option (List PC × Tab × Nat)
  | [], st, t, n => some (st, t, n)
  | x :: xs, st, t, n => match absorbAll P x.get st t n with
    | none => none
    | some (st, t, n) => absorbTasks P xs st t n

/-- The whole search: `some n` when it has ended, with `n` claims followed. -/
def loop (P : Par) (batch piece : Nat) : Nat → List PC → Tab → Nat → Option Nat
  | 0, _, _, _ => none
  | f + 1, st, t, n => match st with
    | [] => some n
    | x :: st => let p := (x :: st).splitAt batch
      match absorbTasks P (tasks piece 1000 p.1) p.2 t n with
      | none => none
      | some (st, t, n) => loop P batch piece f st t n

def emptyTab (n : Nat) : Tab := ⟨.replicate n 0, .replicate n 0, .replicate n 0, .replicate n 0, .replicate n 0⟩

/-- The search starts with the claim that says nothing. -/
def search (P : Par) (batch piece : Nat) : Option Nat :=
  loop P batch piece fuel [⟨ALL, 0, 0, 0, 0, 0⟩] (emptyTab (2 ^ P.s.toNat + 8)) 0

end H726.Tail
