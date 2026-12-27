import Model
import CostRules

/-! # A program for many sweeps at once

Machine: 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---.  `Model.lean` makes one sweep at a time.  Here the regular digits of the
counter are kept as one number, so that any number of sweeps between two irregular ones is a few operations on numbers.

* **A lazy part** `U`: a number `v` and a list of digits, lowest first.  Digit `i` is `v / 4^i % 4`, and its timer (the block
  plus what the digit has taken from it) is `a - v / 4^(i+1)` with a constant `a`.  A count is `v + 1`.  Each digit also stores
  `lim`, the first `v` at which a timer from here on would run out, so the room for counting is read off the lowest digit.
* **The state** `S`: a short concrete part at the left end (`l`, with the lead block in front), a lazy part, then frames
  (irregular chunks with a lazy part behind them) and the end of the tape.
* `go`: up to `t` counts at once through the concrete digits and the lazy part.  `turn`: one irregular sweep whose turn is in
  the concrete part.  `through`: a sweep that carries through the whole first lazy part.  `more`: takes digits out of the lazy
  part when a timer runs out.  `full`: one sweep of `Model.sweep` on the whole tape, needed only a few times.
* `adv`: one move of the program, with a lower bound for its steps; `runs f`: up to `f` moves, until the count reaches `N`.

`FastSound.lean` proves that every move is a run of the machine; `Far.lean` runs the program. -/

namespace Q175626

open H175626 TM

/-- The digit of a separator (4 for any other word). -/
def digit : List Bool → Nat
  | [false] => 0
  | [false, true, true] => 1
  | [false, false] => 2
  | [false, true, false, true] => 3
  | _ => 4

/-- The separator of a digit. -/
def sep : Nat → List Bool
  | 0 => [false]
  | 1 => [false, true, true]
  | 2 => [false, false]
  | _ => [false, true, false, true]

/-- What a digit has taken from its block. -/
def off : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | _ => 2

/-- The chunk of digit `d` with timer `N`. -/
def dg (d N : Nat) : Chunk := (sep d, N - off d)

/-- A digit of the lazy part: its constant, the limit of the count from here on, the number of digits from here on. -/
structure D where
  a : Nat
  lim : Nat
  len : Nat

/-- The chunks of a lazy part. -/
def ups : Nat → List D → List Chunk
  | _, [] => []
  | v, x :: s => dg (v % 4) (x.a - v / 4) :: ups (v / 4) s

/-- A lazy part. -/
structure U where
  v : Nat
  s : List D

def U.chunks (u : U) : List Chunk := ups u.v u.s

/-- Up to `q` counts of the lazy part at once. -/
def goU (u : U) (q : Nat) : U × Nat := match u with
  | ⟨v, []⟩ => (⟨v, []⟩, 0)
  | ⟨v, x :: s⟩ =>
    let p := 1 <<< (2 * x.len)
    let t := min q (min (x.lim - 1 - v) (p - 1 - v % p))
    (⟨v + t, x :: s⟩, t)

/-- Up to `t` counts at once: the digits after them, and how many it did. -/
def go : List Chunk → U → Nat → List Chunk × U × Nat
  | [], u, t => let (u', k) := goU u t; ([], u', k)
  | (w, n) :: r, u, t =>
    let d := digit w
    let N := n + off d
    if 4 ≤ d ∨ N < 2 ∨ t = 0 then ((w, n) :: r, u, 0) else
    let (r', u', k) := go r u (min ((d + t) / 4) (N - 2))
    let m := min t (4 * k + 3 - d)
    (dg ((d + m) % 4) (N - k) :: r', u', m)

/-- Put a digit `d` with the block `n` in front of a lazy part. -/
def push (n d : Nat) (u : U) : U := match u with
  | ⟨v, []⟩ => ⟨4 * v + d, [⟨n + off d + v, 4 * (n + off d + v - 1), 1⟩]⟩
  | ⟨v, x :: s⟩ => ⟨4 * v + d, ⟨n + off d + v, 4 * min (n + off d + v - 1) x.lim, x.len + 1⟩ :: x :: s⟩

/-- A digit that can be counted. -/
def regular (c : Chunk) : Bool := digit c.1 < 4 && c.2 != 0 && 2 ≤ c.2 + off (digit c.1)

/-- Give the regular digits at the top of the concrete part back to the lazy part. -/
def settle : List Chunk → U → List Chunk × U
  | [], u => ([], u)
  | (w, n) :: r, u =>
    let (r', u') := settle r u
    if r'.isEmpty ∧ regular (w, n) then ([], push n (digit w) u') else ((w, n) :: r', u')

/-- Take digits out of the lazy part: one if `b`, else up to the first one that is not a 3 with a block. -/
def pops (b : Bool) : Nat → List D → List Chunk × U
  | v, [] => ([], ⟨v, []⟩)
  | v, x :: s =>
    let c := dg (v % 4) (x.a - v / 4)
    if b = false ∧ v % 4 = 3 ∧ c.2 ≠ 0 then let (r, u) := pops b (v / 4) s; (c :: r, u) else ([c], ⟨v / 4, s⟩)

/-- One sweep whose turn is in the chunks `cs`, after any number of carried digits: does the lead become `1010`, and what
stands there afterwards. -/
def turn (cs : List Chunk) : Option (Bool × List Chunk) :=
  match spanA cs with
  | (_, []) => none
  | (ts, (w, n) :: rest) =>
    match turnOut w n with
      | some (b, out) => some (b, outA ts ++ out ++ rest)
      | none =>
        match n with
        | 0 => none
        | y + 1 =>
          if w = [false, true] then
            match spanB rest with
            | (us, (t, m) :: rest2) =>
              (iOut t m).map (fun out => (true, outA ts ++ ([], y + 1) :: outB us ++ out ++ rest2))
            | (_, []) => none
          else if w = [false, true, false, true, false, true] then
            match spanB rest with
            | (us, (t, m) :: rest2) =>
              (jOut t m).map (fun out => (true, outA ts ++ ([false], y + 2) :: outB us ++ out ++ rest2))
            | (_, []) => none
          else none

/-- Digits 3 up to a word that is not a digit: the next sweep is not a count. -/
def blocked : List Chunk → Bool
  | [] => false
  | (w, n) :: r => match digit w, n with
    | 3, _ + 1 => blocked r
    | 4, _ => true
    | _, n => n == 0

/-- Is the last word followed by no block, so that it belongs to the next word? -/
def openEnd : List Chunk → Bool
  | [] => false
  | [(_, n)] => n == 0
  | _ :: r => openEnd r

/-- A piece of the tape further right: chunks that are not regular digits, and a lazy part behind them. -/
abbrev Frame := List Chunk × U

def fchunks : List Frame → List Chunk
  | [] => []
  | (m, u) :: fs => m ++ u.chunks ++ fchunks fs

/-- The state of the program. -/
structure S where
  /-- the concrete part, with the lead block in front -/
  l : List Chunk
  u : U
  fs : List Frame
  /-- the end of the tape -/
  e : List Chunk

def S.flat (x : S) : List Chunk := x.l ++ x.u.chunks ++ fchunks x.fs ++ x.e

/-- After a sweep: tidy up the concrete part and give regular digits back.  More than eight regular digits in front of
something else become a lazy part of their own. -/
def tidy (l : List Chunk) (u : U) (fs : List Frame) (e : List Chunk) : S := match norm l with
  | [] => ⟨[], u, fs, e⟩
  | c :: r =>
    let (r', u') := settle r u
    let a := r'.takeWhile regular
    if a.length ≤ 8 then ⟨c :: r', u', fs, e⟩ else
    let (a', v) := settle a ⟨0, []⟩
    ⟨c :: a', v, (r'.dropWhile regular, u') :: fs, e⟩

/-- Everything concrete: one sweep of the model. -/
def full (cs : List Chunk) : Option S := (sweep (norm cs)).map fun cs' =>
  let cs' := norm cs'
  match cs'.getLast? with
  | some c => tidy cs'.dropLast ⟨0, []⟩ [] [c]
  | none => ⟨[], ⟨0, []⟩, [], []⟩

/-- Can these chunks stay behind a lazy part? -/
def stays : List Chunk → Bool
  | [] => false
  | (w, n) :: r => w ≠ [] && !((w, n) :: r).all regular

/-- The next sweep carries through all of the concrete and the lazy part. -/
def through (p : Nat) (ts : List (Nat × Nat)) (u : U) (e : List Chunk) : List Frame → Option S
  | [] => if e = [([false, true], 0)] then some ⟨rotL p ts, ⟨u.v + 1, u.s⟩, [], e⟩ else none
  | (m, u') :: fs =>
    match (if openEnd m then none else turn m) with
    | some (b, m') =>
      let m' := norm m'
      if stays m' then some ⟨leadOf b p ts, ⟨u.v + 1, u.s⟩, (m', u') :: fs, e⟩
      else some (tidy (leadOf b p ts ++ ups (u.v + 1) u.s ++ m') u' fs e)
    | none => match pops (openEnd m) u'.v u'.s with
      | ([], _) => none
      | (c, u1) => some ⟨([], p + 2) :: carryA ts, u, (norm (m ++ c), u1) :: fs, e⟩

/-- Is every digit 3, with no timer running out when all of them wrap? -/
def isOver (u : U) : Bool := match u with
  | ⟨_, []⟩ => false
  | ⟨v, x :: _⟩ => v + 1 < x.lim && (v + 1) % (1 <<< (2 * x.len)) == 0

/-- Take digits out of the lazy part, or everything up to the next one. -/
def more (l : List Chunk) (u : U) (fs : List Frame) (e : List Chunk) : Option S :=
  match pops (openEnd l) u.v u.s with
  | ([], _) => match fs with
    | [] => full (l ++ e)
    | (m, u') :: fs => some ⟨norm (l ++ m), u', fs, e⟩
  | (c, u') => some ⟨norm (l ++ c), u', fs, e⟩

/-- One move, and at least how many steps it takes (`T`: the most sweeps to ask for at once). -/
def adv (T : Nat) (x : S) : Option (S × Nat) := match x with
  | ⟨(l, p + 2) :: r, u, fs, e⟩ =>
    if l = [true, false, true, false] then
      some (tidy (([], 2) :: ([false, true, true], p + 1) :: r) u fs e, 0) else
    if l ≠ [] then none else
    let (r', u', t) := if blocked r then (r, u, 0) else go r u T
    if t ≠ 0 then some (⟨norm (([], p + 2 + t) :: r'), u', fs, e⟩, t * p + t * (t - 1) / 2) else
    match (if openEnd r then none else turn r) with
    | some (b, r') => some (tidy (leadOf b p [] ++ r') u fs e, 0)
    | none =>
      if (spanA r).2.isEmpty ∧ isOver u then
        match through p (spanA r).1 u e fs with
        | some y => some (y, 0)
        | none => (more (([], p + 2) :: r ++ u.chunks) ⟨0, []⟩ fs e).map fun y => (y, 0)
      else (more (([], p + 2) :: r) u fs e).map fun y => (y, 0)
  | _ => none

/-- Up to `f` moves, until the steps counted reach `N`: the moves left, the state, and whether `N` was reached. -/
def runs (T N : Nat) : Nat → S → Nat → Nat × S × Bool
  | 0, x, _ => (0, x, false)
  | f + 1, x, c => if N ≤ c then (f, x, true) else
    match adv T x with
    | none => (f, x, false)
    | some (x', k) => runs T N f x' (c + k)

/-- The first sweep start of the run from blank tape, step 176. -/
def s0 : S := ⟨[([true, false, true, false], 5)], ⟨0, []⟩, [], [([false, true], 0)]⟩
end Q175626
