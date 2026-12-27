import TM

/-!
# 1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD: many round trips at once, proved

Between two breaks the tape holds free bits (`Breaks.lean`).  Here every break is a small reader (`mv`): it takes the bits
on its right and gives bits away on its left, and it moves once per visit of the head.  A break does not touch the bits
of the next gap, so the visits may be made later: a break of the chain (`Ch.node`) works through its gap first and keeps
count of the visits it owes to the breaks on its right (`pull`).  Bits are kept as words with counts, and a word that
brings the reader back to its state is crossed any number of times at once (`per`).  Breaks that come close to each
other, the left end and the last steps of a break at the right end are run by the plain table on a window.

* `mv_ok`: every move of the reader is a run of the machine, for all bits and every tape around them.
* `pull_loop`: the chain with owed visits stands for tapes the machine really passes through.
* `far_ok`: if the program `far i n P` finds a 1 at least `P` cells to the right, the machine has made `P` steps from
  blank tape without a halt.

Kernel only.  `FarRun.lean` runs the program.
-/

namespace TM.Breaks

/-- The states. -/
inductive S where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD`. -/
def tr : S → Bool → Option (Bool × Dir × S)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (true, .R, .C)
  | .B, true => some (true, .R, .A)
  | .C, false => some (false, .R, .D)
  | .C, true => some (true, .L, .E)
  | .D, false => some (true, .R, .E)
  | .D, true => some (true, .R, .F)
  | .E, false => some (true, .L, .C)
  | .E, true => some (false, .R, .B)
  | .F, false => none
  | .F, true => some (true, .R, .D)

/-! ### Words in runs -/

abbrev Wd := List Bool
abbrev Run := Wd × Nat

/-- `w` repeated `k` times. -/
def rpt (w : Wd) : Nat → Wd
  | 0 => []
  | k + 1 => w ++ rpt w k

def den : List Run → Wd
  | [] => []
  | (w, k) :: r => rpt w k ++ den r

/-- The runs, last one first. -/
def denR : List Run → Wd
  | [] => []
  | (w, k) :: r => denR r ++ rpt w k

/-- Letters written last (reversed), and before them the runs (last first). -/
structure Back where
  runs : List Run
  lit : Wd
  n : Nat

def Back.w (b : Back) : Wd := denR b.runs ++ b.lit.reverse

def bnil : Back := ⟨[], [], 0⟩

/-- Length of the agreement of `t` with itself shifted by `p` letters. -/
def agree : Wd → Wd → Nat → Nat
  | a :: s, b :: t, n => if a == b then agree s t (n + 1) else n
  | _, _, n => n

/-- The least period up to `f` of a stretch at the front of `t` that is long enough to be a run. -/
def period (t : Wd) (len : Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | f + 1, p =>
    if 3 * p > len then none else
    let a := agree t (t.drop p) 0
    if a ≥ 2 * p ∧ a + p ≥ 24 then some (p, (a + p) / p) else period t len f (p + 1)

/-- Splits a literal into runs and rests (a search; its answer is checked). -/
def split : Nat → Wd → Nat → Wd → List Run → List Run
  | 0, t, _, s, acc => (((s.reverse ++ t), 1) :: acc).reverse
  | f + 1, t, len, s, acc =>
    match t with
    | [] => ((s.reverse, 1) :: acc).reverse
    | a :: t' =>
      match period t len 48 1 with
      | none => split f t' (len - 1) (a :: s) acc
      | some (p, k) => split f (t.drop (p * k)) (len - p * k) [] ((t.take p, k) :: (s.reverse, 1) :: acc)

/-- Cuts the front copies of `u` off `t`. -/
def cutFront (u : Wd) : Nat → Wd → Nat → Wd × Nat
  | 0, t, k => (t, k)
  | f + 1, t, k => if u != [] && u.isPrefixOf t then cutFront u f (t.drop u.length) (k + 1) else (t, k)

/-- A literal behind the runs. -/
def addLit (t : Wd) (r : List Run) : List Run :=
  if t == [] then r else
  match r with
  | (u, k) :: r' =>
    if k ≤ 1 then (rpt u k ++ t, 1) :: r' else
    match cutFront u 1000 t k with
    | (t', k') => if t' == [] then (u, k') :: r' else (t', 1) :: (u, k') :: r'
  | [] => [(t, 1)]

/-- Moves the run `u^k` left over equal letters: `t` (reversed) before it, `s` behind it. -/
def slide : Nat → Wd → Wd → Nat → Wd → Nat → Wd × Wd × Nat × Wd
  | 0, t, u, k, s, _ => (t, u, k, s)
  | f + 1, t, u, k, s, i =>
    match t, u.reverse with
    | a :: t', b :: v =>
      if a == b then
        let u' := b :: v.reverse
        if i + 1 == u.length then (if b :: s == u' then slide f t' u' (k + 1) [] 0 else (t, u, k, s))
        else slide f t' u' k (b :: s) (i + 1)
      else (t, u, k, s)
    | _, _ => (t, u, k, s)

/-- The root of a word. -/
def root (u : Wd) : Nat → Nat → Wd × Nat
  | 0, _ => (u, 1)
  | f + 1, p =>
    if 2 * p > u.length then (u, 1) else
    let j := u.length / p
    if rpt (u.take p) j == u then (u.take p, j) else root u f (p + 1)

/-- The run `u^k` behind the runs. -/
def addRun (u : Wd) (k : Nat) (r : List Run) : List Run :=
  match root u 48 1 with
  | (u, j) =>
    let k := k * j
    match r with
    | (t, c) :: r' =>
      if c ≤ 1 then
        match slide 5000 (rpt t c).reverse u k [] 0 with
        | (t', u', k', s) =>
          if t' == [] then
            match r' with
            | (v, d) :: r'' => if v == u' then addLit s ((v, d + k') :: r'') else addLit s ((u', k') :: r')
            | [] => addLit s [(u', k')]
          else addLit s ((u', k') :: (t'.reverse, 1) :: r')
      else if t == u then (t, c + k) :: r' else (u, k) :: r
    | [] => [(u, k)]

def addAll : List Run → List Run → List Run
  | [], r => r
  | (u, k) :: l, r => addAll l (if k ≤ 1 then addLit (rpt u k) r else addRun u k r)

/-- The literal packed into runs. -/
def pack (t : Wd) (r : List Run) : List Run :=
  let l := split 5000 t t.length [] []
  if den l == t then addAll l r else addLit t r

def Back.flush (b : Back) : List Run := if b.lit == [] then b.runs else pack b.lit.reverse b.runs

def Back.push (b : Back) (o : Wd) : Back :=
  let n := b.n + o.length
  if n ≥ 200 then ⟨pack (b.lit.reverse ++ o) b.runs, [], 0⟩ else ⟨b.runs, o.reverse ++ b.lit, n⟩

def Back.pushRun (b : Back) (o : Wd) (k : Nat) : Back :=
  if o == [] then b else ⟨addRun o k b.flush, [], 0⟩

/-! ### A break as a reader of letters -/

inductive Md | rest | r0 | s1 | s2 | ts | t0 | t1 | t2
  deriving DecidableEq, Repr

/-- The break behind the letters `0 1^m`; `b`: letters behind it already taken from the gap. -/
structure Sg where
  md : Md
  m : Nat
  b : Wd
  deriving DecidableEq, Repr

inductive Ev | no | visit | pass
  deriving DecidableEq

def ones (m : Nat) : Wd := List.replicate m true

/-- One move of the reader: the new reader, the letters it gives away, and what happens. -/
def mv (s : Sg) : Option (Sg × Wd × Ev) :=
  match s with
  | ⟨.rest, m, b⟩ => some (⟨.r0, 0, ones m ++ b⟩, [], .visit)
  | ⟨.r0, m, false :: b⟩ => some (⟨.r0, m + 1, b⟩, [], .no)
  | ⟨.r0, m, true :: b⟩ => some (⟨.s1, m, b⟩, [], .no)
  | ⟨.s1, m, false :: b⟩ => some (⟨.ts, m + 2, b⟩, [], .pass)
  | ⟨.s1, m, true :: b⟩ => some (⟨.s2, m, b⟩, [], .no)
  | ⟨.s2, m, true :: b⟩ => some (⟨.rest, 0, false :: b⟩, false :: ones (m + 1), .no)
  | ⟨.s2, m, false :: b⟩ => some (⟨.s1, 0, b⟩, false :: ones (m + 1), .no)
  | ⟨.ts, m + 1, true :: false :: b⟩ => some (⟨.rest, 0, false :: ones m ++ b⟩, [false, true], .no)
  | ⟨.ts, m + 1, true :: true :: b⟩ => some (⟨.rest, m + 2, false :: b⟩, [], .no)
  | ⟨.ts, m + 1, false :: b⟩ => some (⟨.t0, 0, b⟩, false :: ones (m + 1), .no)
  | ⟨.t0, 0, false :: b⟩ => some (⟨.t0, 0, b⟩, [false], .no)
  | ⟨.t0, 0, true :: b⟩ => some (⟨.t1, 0, b⟩, [], .no)
  | ⟨.t1, 0, true :: b⟩ => some (⟨.rest, 1, false :: b⟩, [], .no)
  | ⟨.t1, 0, false :: b⟩ => some (⟨.t2, 0, b⟩, [], .no)
  | ⟨.t2, 0, true :: b⟩ => some (⟨.rest, 0, false :: b⟩, [false, true], .no)
  | ⟨.t2, 0, false :: b⟩ => some (⟨.s1, 0, b⟩, [false, true], .no)
  | _ => none

/-- Moves as long as letters are there: visits `v`, passes `p`, letters given away (last first); at most `K` passes, and
with `one` at most one visit. -/
def go (one : Bool) (K : Nat) : Nat → Sg → Nat → Nat → Wd → Sg × Nat × Nat × Wd
  | 0, s, v, p, o => (s, v, p, o)
  | f + 1, s, v, p, o =>
    if p ≥ K ∨ (one = true ∧ v ≥ 1 ∧ s.md = .rest) then (s, v, p, o) else
    match mv s with
    | none => (s, v, p, o)
    | some (s', x, e) =>
      go one K f s' (if e = .visit then v + 1 else v) (if e = .pass then p + 1 else p) (x.reverse ++ o)

/-! ### The chain of breaks -/

/-- Everything right of a gap: breaks with the runs behind them; at the end free data, or a plain piece of tape. -/
inductive Ch where
  | fin
  | clean (z : Wd) (k : Nat)
  | raw (c : Wd)
  | node (s : Sg) (y : List Run) (d : Nat) (z : Ch)

def FU : Nat := 1000000000

/-- `rep` periods of the run `u^c` at once, if the reader comes back to its state after `j` copies. -/
def per (s : Sg) (u : Wd) : Nat → Nat → Sg → Nat → Nat → Wd → Option (Nat × Nat × Nat × Wd)
  | 0, _, _, _, _, _ => none
  | f + 1, j, t, v, p, o =>
    match go false 1000000 FU ⟨t.md, t.m, t.b ++ u⟩ v p o with
    | (t', v', p', o') => if t' = s ∧ p' < 1000000 then some (j + 1, v', p', o'.reverse) else per s u f (j + 1) t' v' p' o'

/-- Cells of the letters `v` (complemented) with the marks before them. -/
def cells : Wd → Wd
  | [] => []
  | x :: v => true :: (!x) :: cells v

/-- The letters not complemented, read from the right. -/
def cellsL (v : Wd) : Wd := (v.reverse.map fun x => [true, x]).flatten

/-- The plain machine on a window; stops when the head leaves on the left (state `E` on a 0), with blank tape on the right. -/
def rawL : Nat → Wd → Wd → S → Option Wd
  | 0, _, _, _ => none
  | f + 1, l, r, q =>
    if l = [] ∧ q = .E ∧ r.head? = some false then some r.tail else
    let c := r.headD false
    let r' := r.tail
    match q, c with
    | .A, false => rawL f (true :: l) r' .B
    | .A, true => (match l with | a :: l => rawL f l (a :: false :: r') .C | [] => none)
    | .B, false => rawL f (true :: l) r' .C
    | .B, true => rawL f (true :: l) r' .A
    | .C, false => rawL f (false :: l) r' .D
    | .C, true => (match l with | a :: l => rawL f l (a :: true :: r') .E | [] => none)
    | .D, false => rawL f (true :: l) r' .E
    | .D, true => rawL f (true :: l) r' .F
    | .E, false => (match l with | a :: l => rawL f l (a :: true :: r') .C | [] => none)
    | .E, true => rawL f (false :: l) r' .B
    | .F, true => rawL f (true :: l) r' .D
    | _, _ => none

/-- Letters of a clean piece of tape that ends in the last letter `0`. -/
def decode : Wd → Option Wd
  | [true, true] => some []
  | true :: x :: r => (decode r).map ((!x) :: ·)
  | _ => none

/-- Without the blank cells at the end. -/
def trim (c : Wd) : Wd := (c.reverse.dropWhile (· == false)).reverse

/-- Responses of a plain piece of tape, until it is clean. -/
def rawN : Nat → Nat → Wd → Option (Ch × Nat)
  | 0, n, c => some (.raw c, n)
  | k + 1, n, c =>
    match decode c with
    | some z => some (.clean z 0, n)
    | none =>
      match rawL FU [true, true] c.tail .A with
      | some c' => if c'.head? = some true then rawN k (n + 1) (trim c') else none
      | none => none

def isFin : Ch → Bool
  | .fin => true
  | _ => false

/-- Fewer than 80 letters. -/
def short : List Run → Nat → Bool
  | [], n => n < 80
  | (w, k) :: r, n => n < 80 && short r (n + w.length * k)

def zo : Wd := [false, true]

/-- The plain tape of a break at rest (head at the right end, before its last letter) with few letters left. -/
def rawRest (s : Sg) (y : Wd) : Option Wd :=
  rawL FU (true :: true :: (cellsL (s.b ++ y) ++ (cellsL (false :: ones s.m)).tail)) [true] .A

/-- `k` responses of the chain (perhaps fewer; the number is returned), written behind `acc`. -/
def pull : Nat → Ch → Nat → Back → Option (Back × Ch × Nat)
  | 0, _, _, _ => none
  | _ + 1, .fin, k, acc => some (if k ≤ 1 then acc.push (rpt zo k) else acc.pushRun zo k, .fin, k)
  | _ + 1, .clean z j, k, acc => some (acc, .clean z (j + k), k)
  | _ + 1, .raw c, k, acc => if c.head? = some true then (rawN k 0 c).map fun x => (acc, x.1, x.2) else none
  | f + 1, .node s y d z, k, acc => if s.md = .ts then loop f s y d z k 0 acc else none
where
  loop : Nat → Sg → List Run → Nat → Ch → Nat → Nat → Back → Option (Back × Ch × Nat)
    | 0, _, _, _, _, _, _, _ => none
    | f + 1, s, y, d, z, k, n, acc =>
      if n ≥ k then (if s.md = .ts then some (acc, .node s y d z, n) else none) else
      let e := isFin z
      if e && s.md == .rest && short y (s.b.length + 2 * d) then
        match rawRest s (den y ++ rpt zo d) with
        | some c => if c.head? = some true then some (acc, .raw (trim c), n + 1) else none
        | none => none
      else
      match go e (k - n) FU s 0 0 [] with
      | (s, v, p, o) =>
        let acc := if o.isEmpty then acc else acc.push o.reverse
        let d := d + v
        let n := n + p
        if n ≥ k then (if s.md = .ts then some (acc, .node s y d z, n) else none) else
        match y with
        | (u, c) :: y' =>
          if c ≤ 1 then loop f ⟨s.md, s.m, s.b ++ rpt u c⟩ y' d z k n acc else
          match (if c ≤ 2 then none else per s u 6 0 s 0 0 []) with
          | none => loop f ⟨s.md, s.m, s.b ++ u⟩ ((u, c - 1) :: y') d z k n acc
          | some (j, v, p, o) =>
            let r := if p = 0 then c / j else min (c / j) ((k - n - 1) / p)
            if r = 0 ∨ n + p * r ≥ k then loop f ⟨s.md, s.m, s.b ++ u⟩ ((u, c - 1) :: y') d z k n acc else
            loop f s ((u, c - j * r) :: y') (d + v * r) z k (n + p * r) (acc.pushRun o r)
        | [] =>
          if d = 0 then none else
          match pull f z d bnil with
          | none => none
          | some (b, z', j) =>
            let y' := b.flush.reverse
            if j = d then
              match z' with
              | .clean w i => loop f s (y' ++ [(w, 1), (zo, i)]) 0 .fin k n acc
              | z' => loop f s y' 0 z' k n acc
            else if j < d then loop f s y' (d - j) z' k n acc else none

/-! ### The left part as plain tape -/

structure Top where
  l : Wd
  r : Wd
  q : S
  y : List Run
  d : Nat
  z : Ch

/-- One step on the window, blank tape on the left. -/
def st1 (l r : Wd) (q : S) : Option (Wd × Wd × S) :=
  match r with
  | [] => none
  | c :: r =>
    let a := l.headD false
    let l' := l.tail
    match q, c with
    | .A, false => some (true :: l, r, .B)
    | .A, true => some (l', a :: false :: r, .C)
    | .B, false => some (true :: l, r, .C)
    | .B, true => some (true :: l, r, .A)
    | .C, false => some (false :: l, r, .D)
    | .C, true => some (l', a :: true :: r, .E)
    | .D, false => some (true :: l, r, .E)
    | .D, true => some (true :: l, r, .F)
    | .E, false => some (l', a :: true :: r, .C)
    | .E, true => some (false :: l, r, .B)
    | .F, true => some (true :: l, r, .D)
    | _, _ => none

/-- Steps until the window is left on the right, or state `E` on a 0 with `i = g`; `i`: cells left of the head. -/
def rawC (g : Nat) : Nat → Nat → Wd → Wd → S → Option (Wd × Wd × S)
  | 0, _, _, _, _ => none
  | f + 1, i, l, r, q =>
    if r.isEmpty || (i == g && q == .E && r.head? == some false) then some (l, r, q) else
    match st1 l r q with
    | none => none
    | some (l', r', q') => rawC g f (if (if q == .E then r.head? == some false else (q == .A || q == .C) && r.head? == some true) then i - 1 else i + 1) l' r' q'

/-- Letters before the next break, at most `f`; and the rest. -/
def scan : Nat → Wd → Nat → Nat × Wd
  | 0, l, n => (n, l)
  | f + 1, true :: _ :: l, n => scan f l (n + 1)
  | _, l, n => (n, l)

def unL : Wd → Wd → Wd × Wd
  | true :: x :: r, acc => unL r ((!x) :: acc)
  | r, acc => (acc, r)

/-- The last break of the window becomes a break of the chain. -/
def promote (t : Top) : Option Top :=
  match t.r with
  | false :: rr =>
    match unL rr [] with
    | (vr, rest) =>
      let m := (vr.takeWhile id).length
      let y1 := (vr.drop (m + 1)).reverse
      match unL (true :: rest) [] with
      | (br, _) =>
        let b := br.reverse
        if m ≥ 1 ∧ rr = cells (y1 ++ false :: ones m) ++ (cells b ++ [true]).tail then
          some { t with r := [false, true], y := [(y1, 1)], d := 0, z := .node ⟨.ts, m, b⟩ t.y t.d t.z }
        else none
  | _ => none

/-- The first break of the chain, with no letters before it, goes back to the window (head at its right end, state `A`). -/
def demote (t : Top) : Option Top :=
  match t.z with
  | .node ⟨.ts, m, b⟩ y d z =>
    some { t with r := (cells (false :: ones m)).tail ++ (cells b ++ [true]).tail, y := y, d := d, z := z }
  | _ => none

/-- Letters as cells read by the head going right. -/
def feedR : Wd → Wd
  | [] => []
  | x :: v => (!x) :: true :: feedR v

def force (t : Top) : Option Top :=
  if t.d = 0 then none else
  match pull FU t.z t.d bnil with
  | none => none
  | some (b, z', j) =>
    let y' := t.y ++ b.flush.reverse
    if j = t.d then
      match z' with
      | .clean w i => some { t with y := y' ++ [(w, 1), (zo, i)], d := 0, z := .fin }
      | z' => some { t with y := y', d := 0, z := z' }
    else if j < t.d then some { t with y := y', d := t.d - j, z := z' } else none

/-- The run to the right end of the window, then letters into it, a visit of the chain, or a new break of the chain. -/
def turn (g : Nat) (t : Top) : Option (Top × Nat) :=
  match rawC g FU t.l.length t.l t.r t.q with
  | none => none
  | some (l, r, q) =>
    let t := { t with l := l, r := r, q := q }
    if r.isEmpty then
      match q, l with
      | .A, true :: true :: l' =>
        match scan 40 l' 0 with
        | (j, _) =>
          if j < 40 then
            match t.y with
            | (u, c) :: y' => if c = 0 then some ({ t with y := y' }, FU) else
                some ({ t with r := feedR u, y := (u, c - 1) :: y' }, FU)
            | [] => if t.d = 0 then (demote t).map (·, FU) else (force t).map (·, FU)
          else
            let (j1, l1) := scan 1000 l' 0
            let (j2, _) := scan 60 (true :: l1) 0
            some ({ t with l := l', r := [false, true], q := .E, d := t.d + 1 }, if j2 = 60 then l'.length - 2 * j1 + 1 - 40 else FU)
      | _, _ => none
    else some ((promote t).getD t, FU)

def turns : Nat → Nat → Top → Option Top
  | 0, _, t => some t
  | n + 1, g, t => match turn g t with
    | some (t', g') => turns n g' t'
    | none => none

/-- All visits still owed. -/
def forceAll : Nat → Top → Option Top
  | 0, _ => none
  | f + 1, t => if t.d = 0 then some t else (force t).bind (forceAll f)

/-- Plain steps from blank tape until the right end is free: state `E`, `0 1 1` from the head on. -/
def start : Nat → Nat → Wd → Wd → S → Option Top
  | 0, _, _, _, _ => none
  | f + 1, n, l, r, q =>
    if n = 0 ∧ q = .E ∧ r = [false, true, true] then some ⟨l, [false, true], .E, [], 0, .fin⟩ else
    match st1 l (if r.isEmpty then [false] else r) q with
    | some (l', r', q') => start f (n - 1) l' r' q'
    | none => none

/-- All visits still owed inside the chain. -/
def settle : Nat → Ch → Option Ch
  | 0, _ => none
  | f + 1, .node s y d z =>
    if d = 0 then (settle f z).map (.node s y 0 ·) else
    match pull FU z d bnil with
    | none => none
    | some (b, z', j) =>
      let y' := y ++ b.flush.reverse
      if j = d then
        match z' with
        | .clean w i => settle f (.node s (y' ++ [(w, 1), (zo, i)]) 0 .fin)
        | z' => settle f (.node s y' 0 z')
      else if j < d then settle f (.node s y' (d - j) z') else none
  | _ + 1, z => some z

def lenR : List Run → Nat
  | [] => 0
  | (w, k) :: r => w.length * k + lenR r

/-- The place of a 1 far out on the tape of a chain without owed visits. -/
def posC : Ch → Option Nat
  | .raw c => if c.head? = some true then some 0 else none
  | .node s y d z =>
    if s.md = .ts ∧ d = 0 ∧ 1 ≤ s.b.length + lenR y then
      (posC z).map fun p => 2 * (s.m + 1) + (2 * (s.b.length + lenR y) + p - 1)
    else none
  | _ => some 0

/-- `i` plain steps at least, then `n` turns; is there a 1 at least `P` cells right of the head then? -/
def far (i n P : Nat) : Bool :=
  match start FU i [] [] .A with
  | none => false
  | some t =>
    match (turns n FU t).bind (forceAll FU) with
    | none => false
    | some t =>
      match (settle FU t.z).bind posC with
      | none => false
      | some p => t.d == 0 && 1 ≤ lenR t.y && P ≤ t.r.length + (2 * lenR t.y + p - 1)
/-! ## The tape around a break -/

/-- The machine gets from `c` to `c'`. -/
def Reach (c c' : Cfg S) : Prop := ∃ n, steps tr n c = some c'

theorem Reach.rfl' {c : Cfg S} : Reach c c := ⟨0, rfl⟩
theorem Reach.trans {a b c : Cfg S} : Reach a b → Reach b c → Reach a c
  | ⟨_, h⟩, ⟨_, h'⟩ => ⟨_, steps_seq tr h h'⟩
theorem reach_of (n : Nat) {c c' : Cfg S} (h : steps tr n c = some c') : Reach c c' := ⟨n, h⟩

/-- Cells right of the head for the letters `v`. -/
def pc : Wd → Tape → Tape
  | [], T => T
  | x :: v, T => cons true (cons (!x) (pc v T))

/-- Cells left of the head for the letters `v` (the last one is nearest). -/
def pl : Wd → Tape → Tape
  | [], L => L
  | x :: v, L => pl v (cons true (cons x L))

theorem pc_append (u v : Wd) (T : Tape) : pc (u ++ v) T = pc u (pc v T) := by
  induction u with
  | nil => rfl
  | cons x u ih => simp only [List.cons_append, pc, ih]

theorem pl_append (u v : Wd) (L : Tape) : pl (u ++ v) L = pl v (pl u L) := by
  induction u generalizing L with
  | nil => rfl
  | cons x u ih => simp only [List.cons_append, pl, ih]

theorem app_cells (v : Wd) (T : Tape) : app (cells v) T = pc v T := by
  induction v with
  | nil => rfl
  | cons x v ih => simp only [cells, app_cons, pc, ih]

theorem app_append (v w : Wd) (X : Tape) : app (v ++ w) X = app v (app w X) := (app_app v w X).symm

theorem app_cellsL (v : Wd) (L : Tape) : app (cellsL v) L = pl v L := by
  induction v generalizing L with
  | nil => rfl
  | cons x v ih =>
    have : cellsL (x :: v) = cellsL v ++ [true, x] := by simp [cellsL]
    rw [this, app_append, ih]; rfl

/-- The head crosses letters to the left. -/
theorem lp (v : Wd) (L T : Tape) : Reach ⟨pl v L, cons false T, .E⟩ ⟨L, cons false (pc v T), .E⟩ := by
  induction v generalizing L T with
  | nil => exact .rfl'
  | cons x v ih =>
    refine (ih _ _).trans ?_
    cases x
    · exact ⟨2, rfl⟩
    · exact ⟨6, rfl⟩

theorem pc_head (v : Wd) (T : Tape) (h : T 0 = true) : pc v T 0 = true := by
  cases v with
  | nil => exact h
  | cons x v => rfl

theorem cons_tail (T : Tape) (h : T 0 = true) : cons true (tail T) = T := by
  funext n; cases n with
  | zero => exact h.symm
  | succ n => rfl

/-- The head crosses letters to the right. -/
theorem rp (v : Wd) (L T : Tape) (h : T 0 = true) :
    Reach ⟨cons true (cons true L), tail (pc v T), .A⟩ ⟨cons true (cons true (pl v L)), tail T, .A⟩ := by
  induction v generalizing L with
  | nil => exact .rfl'
  | cons x v ih =>
    refine Reach.trans ?_ (ih _)
    show Reach ⟨_, cons (!x) (pc v T), .A⟩ _
    rw [← cons_tail _ (pc_head v T h)]
    cases x
    · exact ⟨6, rfl⟩
    · exact ⟨2, rfl⟩

/-- `(11)^(m+1) 0` on the left. -/
def lt (m : Nat) (L : Tape) : Tape := rep (m + 1) [true, true] (cons false L)

theorem lt_succ (m : Nat) (L : Tape) : lt (m + 1) L = cons true (cons true (lt m L)) := rfl
theorem lt_zero (L : Tape) : lt 0 L = cons true (cons true (cons false L)) := rfl

theorem ones_succ (m : Nat) : ones (m + 1) = true :: ones m := rfl
theorem ones_succ' (m : Nat) : ones (m + 1) = ones m ++ [true] := by
  simp [ones, List.replicate_succ']

theorem pl_ones (m : Nat) (L : Tape) : pl (ones m) (cons true L) = cons true (rep m [true, true] L) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ones_succ', pl_append, ih]; rfl

/-- The letters `0 1^(m+1)` on the left. -/
theorem pl_block (m : Nat) (L : Tape) : pl (false :: ones (m + 1)) L = cons true (lt m L) := by
  show pl (ones (m + 1)) (cons true (cons false L)) = _
  rw [pl_ones]; rfl

theorem pl_block_tail (m : Nat) (L : Tape) :
    tail (pl (false :: ones m) L) = rep m [true, true] (cons false L) := by
  show tail (pl (ones m) (cons true (cons false L))) = _
  rw [pl_ones]; rfl

/-- The tape right of a gap, from the letters `0 1^m` of a break on. -/
def TN (m : Nat) (t : Wd) (T : Tape) : Tape := pc (false :: ones m) (tail (pc t T))

/-- The machine at a break: `t` are the letters behind it and `T` the tape behind them. -/
def act (md : Md) (m : Nat) (L : Tape) (t : Wd) (T : Tape) : Cfg S :=
  match md with
  | .rest => ⟨cons true (cons true (pl t (tail (pl (false :: ones m) L)))), tail T, .A⟩
  | .r0 => ⟨lt m L, tail (pc t T), .D⟩
  | .s1 => ⟨cons true (lt m L), pc t T, .E⟩
  | .s2 => ⟨cons true (cons false (cons true (lt m L))), pc t T, .C⟩
  | .ts => ⟨cons true (cons true L), tail (TN m t T), .A⟩
  | .t0 => ⟨lt m L, tail (pc t T), .B⟩
  | .t1 => ⟨cons true (lt m L), pc t T, .C⟩
  | .t2 => ⟨cons true (lt m L), pc (false :: t) T, .C⟩

/-- The head comes back to the break from the right. -/
theorem back (m : Nat) (L T : Tape) (t : Wd) (h : T 0 = true) :
    Reach ⟨tail (pl (false :: ones m) L), cons false (pc t T), .E⟩ (act .r0 0 L (ones m ++ t) T) := by
  have e : tail (pl (false :: ones m) L) = pl (ones m) (cons false L) := by
    rw [pl_block_tail]
    clear h
    induction m with
    | zero => rfl
    | succ m ih => rw [ones_succ', pl_append, ← ih]; rfl
  rw [e]
  refine (lp _ _ _).trans ?_
  rw [← pc_append]
  show Reach ⟨_, cons false (pc (ones m ++ t) T), .E⟩ ⟨_, tail (pc (ones m ++ t) T), .D⟩
  generalize hX : pc (ones m ++ t) T = X
  have hX0 : X 0 = true := by rw [← hX]; exact pc_head _ _ h
  rw [← cons_tail X hX0]
  exact ⟨4, rfl⟩

/-- The run from a waiting break up to its last letter. -/
theorem ts_t0 (m : Nat) (L T : Tape) (t : Wd) : Reach (act .ts (m + 1) L t T) (act .t0 (m + 1) L t T) := by
  show Reach ⟨_, tail (pc (false :: ones (m + 1)) _), .A⟩ _
  rw [ones_succ', ← List.cons_append, pc_append]
  refine (rp _ _ _ rfl).trans ?_
  have : cons true (pl (false :: ones m) L) = lt m L := by
    cases m with
    | zero => rfl
    | succ m => rw [pl_block]; rfl
  show Reach ⟨cons true (cons true (pl (false :: ones m) L)), cons false (tail (pc t T)), .A⟩ _
  rw [this]
  exact ⟨1, rfl⟩

/-- The slip: a break moves back over its ones. -/
theorem slip (m : Nat) (L T : Tape) (t : Wd) (h : T 0 = true) :
    Reach (act .ts (m + 1) L (true :: false :: t) T) (act .rest 0 (pl [false, true] L) (false :: ones m ++ t) T) := by
  refine (ts_t0 m L T _).trans ?_
  have h1 : Reach (act .t0 (m + 1) L (true :: false :: t) T)
      ⟨tail (pl (false :: ones (m + 1)) L), cons false (pc (true :: true :: t) T), .E⟩ := by
    rw [pl_block]
    exact ⟨12, rfl⟩
  refine h1.trans ((back (m + 1) L T _ h).trans ?_)
  have e : ones (m + 1) ++ true :: true :: t = true :: true :: true :: (ones m ++ t) := by
    have : ones (m + 1) ++ true :: true :: t = ones (m + 3) ++ t := by
      rw [ones_succ' (m + 2), ones_succ' (m + 1)]; simp
    rw [this]; rfl
  rw [e]
  have h2 : Reach (act .r0 0 L (true :: true :: true :: (ones m ++ t)) T)
      ⟨cons true (cons true (pl [false] (tail (pl [false] (pl [false, true] L))))), tail (pc (ones m ++ t) T), .A⟩ := by
    generalize hX : pc (ones m ++ t) T = X
    have hX0 : X 0 = true := by rw [← hX]; exact pc_head _ _ h
    show Reach ⟨_, tail (pc [true, true, true] (pc (ones m ++ t) T)), _⟩ _
    rw [hX, ← cons_tail X hX0]
    exact ⟨8, rfl⟩
  refine h2.trans ?_
  have h3 := rp (ones m ++ t) (pl [false] (tail (pl [false] (pl [false, true] L)))) T h
  rw [← pl_append] at h3
  exact h3

/-! ## Moves of the reader -/

/-- A response: the head goes right into the tape `T` and comes back; it leaves the letters `o` and the tape `T'`. -/
def Resp (T : Tape) (o : Wd) (T' : Tape) : Prop :=
  T 0 = true ∧ T' 0 = true ∧ ∀ L, Reach ⟨cons true (cons true L), tail T, .A⟩ ⟨pl o L, cons false T', .E⟩

/-- A visit of a break: the response of the tape behind its letters, seen from the break. -/
theorem visit {T T' : Tape} {o : Wd} (h : Resp T o T') (m : Nat) (L : Tape) (t : Wd) :
    Reach (act .rest m L t T) (act .r0 0 L (ones m ++ (t ++ o)) T') := by
  refine (h.2.2 _).trans ?_
  rw [← pl_append]
  exact (lp _ _ _).trans (back m L T' _ h.2.1)

/-- What the move `mv` says about the machine. -/
def MvOk (s s' : Sg) (x : Wd) (e : Ev) : Prop :=
  ∀ (t : Wd) (T : Tape), T 0 = true →
    match e with
    | .no => ∀ L, Reach (act s.md s.m L (s.b ++ t) T) (act s'.md s'.m (pl x L) (s'.b ++ t) T)
    | .pass => s'.md = .ts ∧ ∀ L, Reach (act s.md s.m L (s.b ++ t) T) ⟨pl x L, cons false (TN s'.m (s'.b ++ t) T), .E⟩
    | .visit => ∀ o T', Resp T o T' → ∀ L, Reach (act s.md s.m L (s.b ++ t) T) (act s'.md s'.m (pl x L) (s'.b ++ t ++ o) T')

theorem rest_of (L T : Tape) (m : Nat) (t : Wd) (h : T 0 = true) :
    Reach ⟨cons true (cons true (pl [false] (tail (pl (false :: ones m) L)))), tail (pc t T), .A⟩
      (act .rest m L (false :: t) T) := by
  have := rp t (pl [false] (tail (pl (false :: ones m) L))) T h
  rw [← pl_append] at this
  exact this

theorem mv_ok {s s' : Sg} {x : Wd} {e : Ev} (h : mv s = some (s', x, e)) : MvOk s s' x e := by
  intro t T hT
  have key : ∀ (v : Wd), ∃ Y, pc v T = cons true Y := fun v => ⟨_, (cons_tail _ (pc_head v T hT)).symm⟩
  unfold mv at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro o T' ho L
    rename_i m b
    have := visit ho m L (b ++ t)
    simpa [List.append_assoc, pl] using this
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i m b
    obtain ⟨Y, hY⟩ := key (b ++ t)
    show Reach ⟨_, cons true (pc (b ++ t) T), _⟩ ⟨_, tail (pc (b ++ t) T), _⟩
    rw [hY]; exact ⟨2, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i m b
    exact ⟨1, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    intro L; rename_i m b
    obtain ⟨Y, hY⟩ := key (b ++ t)
    have h1 : Reach (act .s1 m L (false :: (b ++ t)) T)
        ⟨pl (false :: ones (m + 1)) L, cons false (pc [true] (tail (pc (b ++ t) T))), .E⟩ := by
      rw [pl_block]
      show Reach ⟨_, cons true (cons true (pc (b ++ t) T)), _⟩ _
      rw [hY]; exact ⟨4, rfl⟩
    refine h1.trans ((lp _ _ _).trans ?_)
    rw [← pc_append, List.cons_append, ← ones_succ']
    exact .rfl'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i m b
    exact ⟨2, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i m b
    refine Reach.trans ?_ (rest_of (pl (false :: ones (m + 1)) L) T 0 (b ++ t) hT)
    rw [pl_block]
    obtain ⟨Y, hY⟩ := key (b ++ t)
    show Reach ⟨_, cons true (cons false (pc (b ++ t) T)), _⟩ ⟨_, tail (pc (b ++ t) T), _⟩
    rw [hY]; exact ⟨5, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i m b
    obtain ⟨Y, hY⟩ := key (b ++ t)
    show Reach ⟨_, cons true (cons true (pc (b ++ t) T)), _⟩ ⟨cons true (lt 0 (pl _ _)), pc (b ++ t) T, _⟩
    rw [pl_block, hY]; exact ⟨10, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i m b
    have := slip m L T (b ++ t) hT
    simpa [List.append_assoc] using this
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i m b
    refine (ts_t0 m L T _).trans (Reach.trans ?_ (rest_of L T (m + 2) (b ++ t) hT))
    rw [pl_block]
    obtain ⟨Y, hY⟩ := key (b ++ t)
    show Reach ⟨_, cons false (cons true (cons false (pc (b ++ t) T))), _⟩ ⟨_, tail (pc (b ++ t) T), _⟩
    rw [hY]; exact ⟨6, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i m b
    refine (ts_t0 m L T _).trans ?_
    obtain ⟨Y, hY⟩ := key (b ++ t)
    show Reach ⟨_, cons true (pc (b ++ t) T), _⟩ ⟨lt 0 (pl _ _), tail (pc (b ++ t) T), _⟩
    rw [pl_block, hY]; exact ⟨6, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i b
    obtain ⟨Y, hY⟩ := key (b ++ t)
    show Reach ⟨_, cons true (pc (b ++ t) T), _⟩ ⟨lt 0 (pl _ _), tail (pc (b ++ t) T), _⟩
    rw [hY]; exact ⟨6, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i b
    exact ⟨1, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i b
    refine Reach.trans ?_ (rest_of L T 1 (b ++ t) hT)
    obtain ⟨Y, hY⟩ := key (b ++ t)
    show Reach ⟨_, cons true (cons false (pc (b ++ t) T)), _⟩ ⟨_, tail (pc (b ++ t) T), _⟩
    rw [hY]; exact ⟨5, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L
    exact .rfl'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i b
    refine Reach.trans ?_ (rest_of (pl [false, true] L) T 0 (b ++ t) hT)
    obtain ⟨Y, hY⟩ := key (b ++ t)
    show Reach ⟨_, cons true (cons true (cons true (cons false (pc (b ++ t) T)))), _⟩ ⟨_, tail (pc (b ++ t) T), _⟩
    rw [hY]; exact ⟨23, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    intro L; rename_i b
    obtain ⟨Y, hY⟩ := key (b ++ t)
    show Reach ⟨_, cons true (cons true (cons true (cons true (pc (b ++ t) T)))), _⟩ ⟨cons true (lt 0 (pl _ _)), pc (b ++ t) T, _⟩
    rw [hY]; exact ⟨28, rfl⟩

/-! ## Many responses, and the reader over many letters -/

/-- `k` responses. -/
def Rsp : Nat → Tape → Wd → Tape → Prop
  | 0, T, o, T' => T 0 = true ∧ o = [] ∧ T' = T
  | k + 1, T, o, T' => ∃ o1 T1 o2, Resp T o1 T1 ∧ Rsp k T1 o2 T' ∧ o = o1 ++ o2

theorem Rsp.head {k : Nat} {T T' : Tape} {o : Wd} (h : Rsp k T o T') : T 0 = true := by
  cases k with
  | zero => exact h.1
  | succ k => obtain ⟨_, _, _, h1, _⟩ := h; exact h1.1

theorem Rsp.last {k : Nat} {T T' : Tape} {o : Wd} (h : Rsp k T o T') : T' 0 = true := by
  induction k generalizing T o with
  | zero => obtain ⟨h, _, rfl⟩ := h; exact h
  | succ k ih => obtain ⟨_, _, _, _, h1, _⟩ := h; exact ih h1

theorem Rsp.add {a b : Nat} {T T1 T' : Tape} {o o' : Wd} (h : Rsp a T o T1) (h' : Rsp b T1 o' T') :
    Rsp (a + b) T (o ++ o') T' := by
  induction a generalizing T o with
  | zero => obtain ⟨_, rfl, rfl⟩ := h; simpa using h'
  | succ a ih =>
    obtain ⟨o1, T2, o2, h1, h2, rfl⟩ := h
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ⟨o1, T2, _, h1, ih h2, by simp⟩

theorem Rsp.split {a b : Nat} {T T' : Tape} {o : Wd} (h : Rsp (a + b) T o T') :
    ∃ T1 o1 o2, Rsp a T o1 T1 ∧ Rsp b T1 o2 T' ∧ o = o1 ++ o2 := by
  induction a generalizing T o with
  | zero => rw [Nat.zero_add] at h; exact ⟨T, [], o, ⟨h.head, rfl, rfl⟩, h, rfl⟩
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    obtain ⟨o1, T2, o2, h1, h2, rfl⟩ := h
    obtain ⟨T1, p1, p2, h3, h4, rfl⟩ := ih h2
    exact ⟨T1, o1 ++ p1, p2, ⟨o1, T2, p1, h1, h3, rfl⟩, h4, by simp⟩

/-- The break with the state `md`, `m`, letters `t` and the tape `T` behind them. -/
structure Bk where
  md : Md
  m : Nat
  t : Wd
  T : Tape

def Bk.act (b : Bk) (L : Tape) : Cfg S := Breaks.act b.md b.m L b.t b.T

/-- The run from `b` to `b'` with `p` passes; the letters `o` are given away. -/
def Pas : Nat → Bk → Wd → Bk → Prop
  | 0, b, o, b' => ∀ L, Reach (b.act L) (b'.act (pl o L))
  | p + 1, b, o, b' => ∃ o1 b1 o2, b1.md = .ts ∧ (∀ L, Reach (b.act L) ⟨pl o1 L, cons false (TN b1.m b1.t b1.T), .E⟩) ∧
      Pas p b1 o2 b' ∧ o = o1 ++ o2

theorem Pas.pre {p : Nat} {b b1 b' : Bk} {o1 o2 : Wd} (h : ∀ L, Reach (b.act L) (b1.act (pl o1 L))) (h' : Pas p b1 o2 b') :
    Pas p b (o1 ++ o2) b' := by
  cases p with
  | zero => intro L; rw [pl_append]; exact (h L).trans (h' _)
  | succ p =>
    obtain ⟨p1, b2, p2, h1, h2, h3, rfl⟩ := h'
    refine ⟨o1 ++ p1, b2, p2, h1, fun L => ?_, h3, by simp⟩
    rw [pl_append]; exact (h L).trans (h2 _)

theorem Pas.trans {p q : Nat} {b b1 b' : Bk} {o1 o2 : Wd} (h : Pas p b o1 b1) (h' : Pas q b1 o2 b') :
    Pas (p + q) b (o1 ++ o2) b' := by
  induction p generalizing b o1 with
  | zero => rw [Nat.zero_add]; exact h'.pre h
  | succ p ih =>
    obtain ⟨p1, b2, p2, h1, h2, h3, rfl⟩ := h
    rw [show p + 1 + q = (p + q) + 1 by omega]
    exact ⟨p1, b2, _, h1, h2, ih h3, by simp⟩

/-- The reader goes from `s` over the letters `x` to `s'`, with `v` visits, `p` passes and the letters `o` given away. -/
def Rd (s : Sg) (x : Wd) (v p : Nat) (o : Wd) (s' : Sg) : Prop :=
  ∀ (t : Wd) (T T' : Tape) (O : Wd), Rsp v T O T' →
    Pas p ⟨s.md, s.m, s.b ++ (x ++ t), T⟩ o ⟨s'.md, s'.m, s'.b ++ (t ++ O), T'⟩

theorem Rd.zero (s : Sg) : Rd s [] 0 0 [] s := by
  intro t T T' O h
  obtain ⟨_, rfl, rfl⟩ := h
  intro L
  simp only [List.nil_append, List.append_nil]
  exact .rfl'

theorem Rd.trans {s s1 s' : Sg} {x y o o' : Wd} {v v' p p' : Nat} (h : Rd s x v p o s1) (h' : Rd s1 y v' p' o' s') :
    Rd s (x ++ y) (v + v') (p + p') (o ++ o') s' := by
  intro t T T' O hr
  obtain ⟨T1, O1, O2, h1, h2, rfl⟩ := hr.split
  have a := h (y ++ t) T T1 O1 h1
  have b := h' (t ++ O1) T1 T' O2 h2
  rw [← List.append_assoc y t O1] at b
  have := a.trans b
  simpa only [List.append_assoc] using this

theorem Rd.feed {s s' : Sg} {x o : Wd} {v p : Nat} (h : Rd ⟨s.md, s.m, s.b ++ x⟩ [] v p o s') : Rd s x v p o s' := by
  intro t T T' O hr
  have := h t T T' O hr
  simpa only [List.nil_append, List.append_assoc] using this

theorem Rd.rpt {s : Sg} {x o : Wd} {v p : Nat} (h : Rd s x v p o s) (r : Nat) :
    Rd s (rpt x r) (v * r) (p * r) (rpt o r) s := by
  induction r with
  | zero => exact .zero s
  | succ r ih =>
    have := h.trans ih
    rw [show v * (r + 1) = v + v * r by rw [Nat.mul_succ, Nat.add_comm],
      show p * (r + 1) = p + p * r by rw [Nat.mul_succ, Nat.add_comm]]
    exact this

theorem mv_rd {s s' : Sg} {x : Wd} {e : Ev} (h : mv s = some (s', x, e)) :
    Rd s [] (if e = .visit then 1 else 0) (if e = .pass then 1 else 0) x s' := by
  intro t T T' O hr
  have hm := mv_ok h t T hr.head
  cases e with
  | no =>
    obtain ⟨_, rfl, rfl⟩ := hr
    simp only [List.append_nil, List.nil_append]
    exact hm
  | visit =>
    obtain ⟨o1, T1, o2, h1, ⟨_, rfl, rfl⟩, rfl⟩ := hr
    simp only [List.append_nil, List.nil_append]
    have := hm o1 _ h1
    intro L
    have := this L
    rw [List.append_assoc] at this
    exact this
  | pass =>
    obtain ⟨_, rfl, rfl⟩ := hr
    simp only [List.append_nil, List.nil_append]
    refine ⟨x, ⟨s'.md, s'.m, s'.b ++ t, T'⟩, [], hm.1, hm.2, ?_, by simp⟩
    intro L; exact .rfl'

theorem go_ok (one : Bool) (K : Nat) : ∀ (f : Nat) (s : Sg) (v p : Nat) (o : Wd) (s' : Sg) (v' p' : Nat) (o' : Wd),
    go one K f s v p o = (s', v', p', o') →
    ∃ dv dp d, v' = v + dv ∧ p' = p + dp ∧ o'.reverse = o.reverse ++ d ∧ Rd s [] dv dp d s'
  | 0, s, v, p, o, s', v', p', o', h => by
    cases h; exact ⟨0, 0, [], rfl, rfl, by simp, .zero s⟩
  | f + 1, s, v, p, o, s', v', p', o', h => by
    unfold go at h
    split at h
    · cases h; exact ⟨0, 0, [], rfl, rfl, by simp, .zero s⟩
    · split at h
      · cases h; exact ⟨0, 0, [], rfl, rfl, by simp, .zero s⟩
      · rename_i s1 x e hm
        obtain ⟨dv, dp, d, h1, h2, h3, h4⟩ := go_ok one K f _ _ _ _ _ _ _ _ h
        refine ⟨_, _, _, ?_, ?_, ?_, (mv_rd hm).trans h4⟩
        · rw [h1]; cases e <;> simp <;> omega
        · rw [h2]; cases e <;> simp <;> omega
        · rw [h3]; simp

theorem rpt_succ' (u : Wd) (j : Nat) : Breaks.rpt u (j + 1) = Breaks.rpt u j ++ u := by
  induction j with
  | zero => simp [Breaks.rpt]
  | succ j ih =>
    show u ++ Breaks.rpt u (j + 1) = (u ++ Breaks.rpt u j) ++ u
    rw [ih, List.append_assoc]

theorem per_ok (s : Sg) (u : Wd) : ∀ (f j : Nat) (t : Sg) (v p : Nat) (o : Wd) (j' v' p' : Nat) (o' : Wd),
    per s u f j t v p o = some (j', v', p', o') → Rd s (rpt u j) v p o.reverse t →
    0 < j' ∧ Rd s (rpt u j') v' p' o' s
  | 0, _, _, _, _, _, _, _, _, _, h, _ => by cases h
  | f + 1, j, t, v, p, o, j', v', p', o', h, hr => by
    unfold per at h
    split at h
    rename_i t1 v1 p1 o1 hg
    obtain ⟨dv, dp, d, h1, h2, h3, h4⟩ := go_ok _ _ _ _ _ _ _ _ _ _ _ hg
    have h5 : Rd s (rpt u (j + 1)) v1 p1 o1.reverse t1 := by
      have := hr.trans h4.feed
      rw [h1, h2, h3]
      rw [rpt_succ']; exact this
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rw [hc.1] at h5
      exact ⟨Nat.succ_pos _, h5⟩
    · exact per_ok s u f _ _ _ _ _ _ _ _ _ h h5

/-! ## The words in runs keep their text -/

theorem rpt_add (w : Wd) (a b : Nat) : rpt w (a + b) = rpt w a ++ rpt w b := by
  induction a with
  | zero => simp [rpt]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega, rpt, ih, rpt, List.append_assoc]

theorem rpt_one (w : Wd) : rpt w 1 = w := by simp [rpt]

theorem rpt_comm (w : Wd) (k : Nat) : rpt w k ++ w = w ++ rpt w k := by
  rw [← rpt_succ']; rfl

theorem rpt_mul (w : Wd) (a b : Nat) : rpt (rpt w a) b = rpt w (b * a) := by
  induction b with
  | zero => simp [rpt]
  | succ b ih => rw [rpt, ih, ← rpt_add]; congr 1; rw [Nat.succ_mul, Nat.add_comm]

theorem den_append (a b : List Run) : den (a ++ b) = den a ++ den b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [den, ih]

theorem den_reverse (a : List Run) : den a.reverse = denR a := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [den_append, den, denR, ih]

theorem cutFront_ok (u : Wd) : ∀ (f : Nat) (t : Wd) (k : Nat),
    rpt u (cutFront u f t k).2 ++ (cutFront u f t k).1 = rpt u k ++ t
  | 0, t, k => rfl
  | f + 1, t, k => by
    unfold cutFront
    split
    · rename_i h
      rw [cutFront_ok u f]
      simp only [Bool.and_eq_true] at h
      obtain ⟨x, rfl⟩ := List.isPrefixOf_iff_prefix.1 h.2
      rw [List.drop_left, rpt_succ', List.append_assoc]
    · rfl

theorem addLit_ok (t : Wd) (r : List Run) : denR (addLit t r) = denR r ++ t := by
  unfold addLit
  split
  · rename_i h; simp at h; simp [h]
  · split
    · rename_i u k r'
      split
      · simp [denR, rpt]
      · have := cutFront_ok u 1000 t k
        split
        rename_i t' k' hc
        rw [hc] at this
        simp only at this
        split
        · rename_i h; simp at h; subst h
          simp only [denR, List.append_assoc]; rw [← this]; simp
        · simp only [denR, rpt_one, List.append_assoc]; rw [← this]
    · simp [denR, rpt]

theorem rot1 (u : Wd) (a : Bool) (k : Nat) : a :: rpt (u ++ [a]) k = rpt (a :: u) k ++ [a] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rpt, rpt, List.append_assoc (a :: u), ← ih]; simp

theorem slide_ok : ∀ (f : Nat) (t u : Wd) (k : Nat) (s : Wd) (i : Nat) (t' u' : Wd) (k' : Nat) (s' : Wd),
    slide f t u k s i = (t', u', k', s') → t'.reverse ++ rpt u' k' ++ s' = t.reverse ++ rpt u k ++ s
  | 0, t, u, k, s, i, t', u', k', s', h => by cases h; rfl
  | f + 1, t, u, k, s, i, t', u', k', s', h => by
    unfold slide at h
    split at h
    · rename_i a t1 b v hu
      have e : u = v.reverse ++ [b] := by rw [← List.reverse_reverse u, hu]; simp
      split at h
      · rename_i hab
        have hab : a = b := by simpa using hab
        subst hab
        have key : (a :: t1).reverse ++ rpt u k ++ s = t1.reverse ++ rpt (a :: v.reverse) k ++ a :: s := by
          have := rot1 v.reverse a k
          rw [← e] at this
          have h2 : a :: rpt u k ++ s = rpt (a :: v.reverse) k ++ [a] ++ s := by rw [this]
          simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h2 ⊢
          rw [h2]
        simp only at h
        split at h
        · split at h
          · rename_i hs
            have hs : a :: s = a :: v.reverse := by simpa using hs
            rw [slide_ok f _ _ _ _ _ _ _ _ _ h, key, hs, rpt_succ']
            simp
          · cases h; rfl
        · rw [slide_ok f _ _ _ _ _ _ _ _ _ h, key]
      · cases h; rfl
    · cases h; rfl

theorem root_ok (u : Wd) : ∀ (f p : Nat), rpt (root u f p).1 (root u f p).2 = u
  | 0, p => rpt_one u
  | f + 1, p => by
    unfold root
    split
    · exact rpt_one u
    · simp only
      split
      · rename_i h; simpa using h
      · exact root_ok u f _

theorem addRun_ok (u : Wd) (k : Nat) (r : List Run) : denR (addRun u k r) = denR r ++ rpt u k := by
  unfold addRun
  have hr := root_ok u 48 1
  split
  rename_i u1 j hj
  rw [hj] at hr
  simp only at hr
  have hr : rpt u k = rpt u1 (k * j) := by rw [← rpt_mul, hr]
  simp only
  rw [hr]
  generalize k * j = k
  split
  · rename_i t c r'
    split
    · generalize hs : slide 5000 (rpt t c).reverse u1 k [] 0 = q
      obtain ⟨t', u', k', s⟩ := q
      simp only
      have h := slide_ok _ _ _ _ _ _ _ _ _ _ hs
      simp only [List.reverse_reverse, List.append_nil] at h
      split
      · rename_i ht
        have ht : t' = [] := by simpa using ht
        subst ht
        simp only [List.reverse_nil, List.nil_append] at h
        split
        · rename_i v d r''
          split
          · rename_i hv
            have hv : v = u' := by simpa using hv
            subst hv
            simp only [addLit_ok, denR, List.append_assoc]; rw [← h, rpt_add]; simp
          · simp only [addLit_ok, denR, List.append_assoc]; rw [← h]
        · simp only [addLit_ok, denR, List.append_assoc]; rw [← h]
      · simp only [addLit_ok, denR, List.append_assoc, rpt_one]; rw [← h]; simp
    · split
      · rename_i ht
        have ht : t = u1 := by simpa using ht
        subst ht
        simp only [denR, rpt_add, List.append_assoc]
      · simp only [denR]
  · simp [denR]

theorem addAll_ok : ∀ (l r : List Run), denR (addAll l r) = denR r ++ den l
  | [], r => by simp [addAll, den]
  | (u, k) :: l, r => by
    unfold addAll
    rw [addAll_ok l]
    split <;> simp only [addLit_ok, addRun_ok, den, List.append_assoc]

theorem pack_ok (t : Wd) (r : List Run) : denR (pack t r) = denR r ++ t := by
  unfold pack
  simp only
  split
  · rename_i h; rw [addAll_ok]; congr 1; simpa using h
  · exact addLit_ok t r

theorem flush_ok (b : Back) : denR b.flush = b.w := by
  unfold Back.flush Back.w
  split
  · rename_i h
    have h : b.lit = [] := by simpa using h
    simp [h]
  · exact pack_ok _ _

theorem push_ok (b : Back) (o : Wd) : (b.push o).w = b.w ++ o := by
  unfold Back.push
  simp only
  split
  · simp [Back.w, pack_ok]
  · simp [Back.w]

theorem pushRun_ok (b : Back) (o : Wd) (k : Nat) : (b.pushRun o k).w = b.w ++ rpt o k := by
  unfold Back.pushRun
  split
  · rename_i h
    have h : o = [] := by simpa using h
    subst h
    have : rpt [] k = [] := by induction k with
      | zero => rfl
      | succ k ih => simp [rpt, ih]
    simp [this]
  · show denR (addRun o k b.flush) ++ _ = _
    rw [addRun_ok, flush_ok]; simp

/-! ## The chain of breaks -/

/-- Free tape: one more letter `0`. -/
def fT : Tape := cons true (cons true blank)

theorem fin_resp : Resp fT zo fT := ⟨rfl, rfl, fun L => by
  have h : ∀ X : Tape, steps tr 10 ⟨cons true (cons true L), cons true (cons false (cons false (cons false (cons false X)))), .A⟩
      = some ⟨pl zo L, cons false (cons true (cons true X)), .E⟩ := fun X => rfl
  have := h blank
  simp only [cons_false_blank] at this
  exact ⟨10, this⟩⟩

theorem fin_rsp : ∀ k, Rsp k fT (rpt zo k) fT
  | 0 => ⟨rfl, rfl, rfl⟩
  | k + 1 => ⟨zo, fT, rpt zo k, fin_resp, fin_rsp k, rfl⟩

theorem clean_resp (u : Wd) : Resp (pc u fT) [] (pc (u ++ zo) fT) := by
  refine ⟨pc_head _ _ rfl, pc_head _ _ rfl, fun L => ?_⟩
  refine (rp u L fT rfl).trans ((fin_resp.2.2 _).trans ?_)
  rw [← pl_append]
  exact lp _ _ _

theorem clean_rsp (z : Wd) (j : Nat) : ∀ k, Rsp k (pc (z ++ rpt zo j) fT) [] (pc (z ++ rpt zo (j + k)) fT)
  | 0 => ⟨pc_head _ _ rfl, rfl, rfl⟩
  | k + 1 => by
    refine ⟨[], _, [], clean_resp _, ?_, rfl⟩
    have := clean_rsp z (j + 1) k
    rw [show j + 1 + k = j + (k + 1) by omega, rpt_succ', ← List.append_assoc] at this
    exact this

/-- The tapes a chain stands for: behind every break as many responses are still to come as it has visits owed. -/
def D : Ch → Tape → Prop
  | .fin, T => T = fT
  | .clean z k, T => T = pc (z ++ rpt zo k) fT
  | .raw c, T => T = app c blank ∧ T 0 = true
  | .node s y d z, T => s.md = .ts ∧ ∃ T1 O T2, D z T1 ∧ Rsp d T1 O T2 ∧ T = TN s.m (s.b ++ (den y ++ O)) T2

theorem app_blank_cons (r : Wd) : app r blank = cons (r.headD false) (app r.tail blank) := by
  cases r with
  | nil => exact cons_false_blank.symm
  | cons a r => rfl

theorem rawL_ok : ∀ (f : Nat) (l r : Wd) (q : S) (r' : Wd), rawL f l r q = some r' →
    ∀ L, Reach ⟨app l L, app r blank, q⟩ ⟨L, cons false (app r' blank), .E⟩
  | 0, _, _, _, _, h, _ => by cases h
  | f + 1, l, r, q, r', h, L => by
    unfold rawL at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, h3⟩ := hc
      cases h
      cases r with
      | nil => simp at h3
      | cons a r => simp at h3; subst h3; exact .rfl'
    · rw [app_blank_cons r]
      simp only at h
      generalize r.headD false = c at h ⊢
      generalize r.tail = r at h ⊢
      split at h
      case h_2 => split at h; exact .trans ⟨1, rfl⟩ (rawL_ok f _ _ _ _ h L); cases h
      case h_6 => split at h; exact .trans ⟨1, rfl⟩ (rawL_ok f _ _ _ _ h L); cases h
      case h_9 => split at h; exact .trans ⟨1, rfl⟩ (rawL_ok f _ _ _ _ h L); cases h
      case h_12 => cases h
      all_goals exact .trans ⟨1, rfl⟩ (rawL_ok f _ _ _ _ h L)

theorem app_false_rev : ∀ (w : Wd), app ((w.dropWhile (· == false)).reverse) blank = app w.reverse blank
  | [] => rfl
  | a :: w => by
    rw [List.dropWhile_cons]
    split
    · rename_i h
      have h : a = false := by simpa using h
      subst h
      rw [app_false_rev w, List.reverse_cons, app_append]
      show _ = app w.reverse (cons false blank)
      rw [cons_false_blank]
    · rfl

theorem trim_ok (c : Wd) : app (trim c) blank = app c blank := by
  unfold trim; rw [app_false_rev, List.reverse_reverse]

theorem decode_ok : ∀ (c z : Wd), decode c = some z → app c blank = pc z fT
  | [], _, h => by simp [decode] at h
  | [_], _, h => by cases ‹Bool› <;> simp [decode] at h
  | false :: _ :: _, _, h => by simp [decode] at h
  | true :: x :: r, z, h => by
    unfold decode at h
    split at h
    · rename_i e; cases e; cases h; rfl
    · rename_i e; injection e with e1 e2; injection e2 with e2 e3; subst e2; subst e3
      rw [Option.map_eq_some_iff] at h
      obtain ⟨z', h1, rfl⟩ := h
      show cons true (cons x (app r blank)) = cons true (cons (!(!x)) (pc z' fT))
      rw [decode_ok r z' h1, Bool.not_not]
    · cases h

theorem app_head (c : Wd) (h : c.head? = some true) : app c blank 0 = true := by
  cases c with
  | nil => simp at h
  | cons a c => simp at h; subst h; rfl

theorem app_tail (c : Wd) : tail (app c blank) = app c.tail blank := by
  cases c <;> rfl

theorem rawN_ok : ∀ (k n : Nat) (c : Wd) (z : Ch) (j : Nat), rawN k n c = some (z, j) → app c blank 0 = true →
    n ≤ j ∧ ∀ T', D z T' → Rsp (j - n) (app c blank) [] T'
  | 0, n, c, z, j, h, hc => by
    unfold rawN at h
    cases h
    refine ⟨Nat.le_refl _, ?_⟩
    rintro T' ⟨rfl, _⟩
    rw [Nat.sub_self]; exact ⟨hc, rfl, rfl⟩
  | k + 1, n, c, z, j, h, hc => by
    unfold rawN at h
    split at h
    · rename_i w hw
      cases h
      refine ⟨Nat.le_refl _, ?_⟩
      rintro T' rfl
      rw [Nat.sub_self]
      refine ⟨hc, rfl, ?_⟩
      rw [decode_ok _ _ hw]; simp [rpt]
    · split at h
      · rename_i c' hr
        split at h
        · rename_i hh
          have h1 : app (trim c') blank 0 = true := by rw [trim_ok]; exact app_head _ hh
          obtain ⟨h2, h3⟩ := rawN_ok k (n + 1) _ _ _ h h1
          refine ⟨by omega, fun T' hT => ?_⟩
          rw [show j - n = (j - (n + 1)) + 1 by omega]
          refine ⟨[], _, [], ⟨hc, h1, fun L => ?_⟩, h3 T' hT, rfl⟩
          rw [app_tail, trim_ok]
          exact rawL_ok _ _ _ _ _ hr L
        · cases h
      · cases h

theorem act_shift (b : Md) (m : Nat) (t u : Wd) (T : Tape) (hT : T 0 = true) (L : Tape) :
    Reach (act b m L t (pc u T)) (act b m L (t ++ u) T) := by
  cases b
  case rest =>
    show Reach ⟨cons true (cons true (pl t _)), tail (pc u T), .A⟩ ⟨cons true (cons true (pl (t ++ u) _)), _, _⟩
    rw [pl_append]
    exact rp u _ T hT
  all_goals (simp only [act, TN, pc_append, pc]; exact .rfl')

/-- `q` passes from `b`, the last one leaving the tape `T'`. -/
def PR : Nat → Bk → Wd → Tape → Prop
  | 0, b, o, T' => b.md = .ts ∧ o = [] ∧ T' = TN b.m b.t b.T
  | q + 1, b, o, T' => ∃ o1 T1 o2, T1 0 = true ∧ (∀ L, Reach (b.act L) ⟨pl o1 L, cons false T1, .E⟩) ∧ Rsp q T1 o2 T' ∧
      o = o1 ++ o2

theorem PR.rsp {q : Nat} {b : Bk} {o : Wd} {T' : Tape} (hb : b.md = .ts) (h : PR q b o T') :
    Rsp q (TN b.m b.t b.T) o T' := by
  cases q with
  | zero => obtain ⟨_, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
  | succ q =>
    obtain ⟨o1, T1, o2, h1, h2, h3, rfl⟩ := h
    refine ⟨o1, T1, o2, ⟨rfl, h1, fun L => ?_⟩, h3, rfl⟩
    have := h2 L
    unfold Bk.act at this
    rw [hb] at this
    exact this

theorem PR.pre {q : Nat} {b b1 : Bk} {o1 o2 : Wd} {T' : Tape} (hq : 0 < q)
    (h : ∀ L, Reach (b.act L) (b1.act (pl o1 L))) (h' : PR q b1 o2 T') : PR q b (o1 ++ o2) T' := by
  cases q with
  | zero => omega
  | succ q =>
    obtain ⟨p1, T1, p2, h1, h2, h3, rfl⟩ := h'
    refine ⟨o1 ++ p1, T1, p2, h1, fun L => ?_, h3, by simp⟩
    rw [pl_append]; exact (h L).trans (h2 _)

theorem PR.trans {q : Nat} {b1 : Bk} {o2 : Wd} {T' : Tape} (hq : 0 < q) (h' : PR q b1 o2 T') :
    ∀ {p : Nat} {b : Bk} {o1 : Wd}, Pas p b o1 b1 → PR (p + q) b (o1 ++ o2) T'
  | 0, _, _, h => by rw [Nat.zero_add]; exact h'.pre hq h
  | p + 1, _, _, h => by
    obtain ⟨p1, b2, p2, h1, h2, h3, rfl⟩ := h
    rw [show p + 1 + q = (p + q) + 1 by omega]
    exact ⟨p1, _, p2 ++ o2, rfl, h2, (PR.trans hq h' h3).rsp h1, by simp⟩

/-- As `Rd`, ending with a pass. -/
def RdE (s : Sg) (v p : Nat) (o : Wd) (s' : Sg) : Prop :=
  s'.md = .ts ∧ ∀ (t : Wd) (T T' : Tape) (O : Wd), Rsp v T O T' →
    PR p ⟨s.md, s.m, s.b ++ t, T⟩ o (TN s'.m (s'.b ++ (t ++ O)) T')

theorem go_end (one : Bool) (K : Nat) : ∀ (f : Nat) (s : Sg) (v p : Nat) (o : Wd) (s' : Sg) (v' p' : Nat) (o' : Wd),
    go one K f s v p o = (s', v', p', o') → p < K → K ≤ p' →
    ∃ dv dp d, 0 < dp ∧ v' = v + dv ∧ p' = p + dp ∧ o'.reverse = o.reverse ++ d ∧ RdE s dv dp d s'
  | 0, s, v, p, o, s', v', p', o', h, h1, h2 => by cases h; omega
  | f + 1, s, v, p, o, s', v', p', o', h, h1, h2 => by
    unfold go at h
    split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · rename_i s1 x e hm
        by_cases hp : (if e = .pass then p + 1 else p) < K
        · obtain ⟨dv, dp, d, h0, h3, h4, h5, h6, h7⟩ := go_end one K f _ _ _ _ _ _ _ _ h hp h2
          refine ⟨(if e = .visit then 1 else 0) + dv, (if e = .pass then 1 else 0) + dp, x ++ d, by omega, ?_, ?_, ?_, h6, ?_⟩
          · rw [h3]; cases e <;> simp <;> omega
          · rw [h4]; cases e <;> simp <;> omega
          · rw [h5]; simp
          · intro t T T' O hr
            obtain ⟨T1, O1, O2, r1, r2, rfl⟩ := hr.split
            have a := mv_rd hm t T T1 O1 r1
            have b := h7 (t ++ O1) T1 T' O2 r2
            simp only [List.nil_append] at a
            rw [List.append_assoc] at b
            exact PR.trans h0 b a
        · have he : e = .pass := by
            cases e <;> simp at hp ⊢ <;> omega
          subst he
          have hs : go one K f s1 v (p + 1) (x.reverse ++ o) = (s1, v, p + 1, x.reverse ++ o) := by
            cases f with
            | zero => rfl
            | succ f => unfold go; rw [ite_eq_left (Or.inl (by simpa using hp))]
          simp only [reduceCtorEq, ite_true, ite_false] at h
          rw [hs] at h
          cases h
          refine ⟨0, 1, x, by omega, rfl, rfl, by simp, ?_, ?_⟩
          · exact (mv_ok hm [] fT rfl).1
          · intro t T T' O hr
            have hm := mv_ok hm t T hr.head
            obtain ⟨_, rfl, rfl⟩ := hr
            exact ⟨x, _, [], rfl, hm.2, ⟨rfl, rfl, by simp⟩, by simp⟩

/-- What a result of `pull.loop` says: `y` is the text of the gap, `a` and `w` the letters given away before and after. -/
def LC (s : Sg) (y : Wd) (d : Nat) (z : Ch) (k n j : Nat) (a w : Wd) (T' : Tape) : Prop :=
  ∃ T1 O T2 o, D z T1 ∧ Rsp d T1 O T2 ∧ n ≤ j ∧ (n < k → n < j) ∧
    PR (j - n) ⟨s.md, s.m, s.b ++ (y ++ O), T2⟩ o T' ∧ w = a ++ o

theorem LC.step {s s' : Sg} {x y o a w : Wd} {v p d k n j : Nat} {z : Ch} {T' : Tape} (hr : Rd s x v p o s')
    (hk : n + p < k) (h : LC s' y (d + v) z k (n + p) j (a ++ o) w T') : LC s (x ++ y) d z k n j a w T' := by
  obtain ⟨T1, O, T2, o2, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨T3, O1, O2, h7, h8, rfl⟩ := h2.split
  have h4 := h4 hk
  refine ⟨T1, O1, T3, o ++ o2, h1, h7, by omega, fun _ => by omega, ?_, by rw [h6, List.append_assoc]⟩
  have := hr (y ++ O1) T3 T2 O2 h8
  rw [List.append_assoc y O1 O2] at this
  have := PR.trans (by omega) h5 this
  rw [show p + (j - (n + p)) = j - n by omega] at this
  simpa only [List.append_assoc] using this

theorem LC.feed {s : Sg} {x y a w : Wd} {d k n j : Nat} {z : Ch} {T' : Tape}
    (h : LC ⟨s.md, s.m, s.b ++ x⟩ y d z k n j a w T') : LC s (x ++ y) d z k n j a w T' := by
  obtain ⟨T1, O, T2, o2, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨T1, O, T2, o2, h1, h2, h3, h4, ?_, h6⟩
  simpa only [List.append_assoc] using h5

theorem LC.done {s s' : Sg} {y o a w : Wd} {v p d k n : Nat} {z : Ch} {T' : Tape} (hr : RdE s v p o s') (hp : 0 < p)
    (hD : ∃ T1 O T2, D z T1 ∧ Rsp (d + v) T1 O T2 ∧ T' = TN s'.m (s'.b ++ (y ++ O)) T2) (hw : w = a ++ o) :
    LC s y d z k n (n + p) a w T' := by
  obtain ⟨T1, O, T2, h1, h2, rfl⟩ := hD
  obtain ⟨T3, O1, O2, h7, h8, rfl⟩ := h2.split
  refine ⟨T1, O1, T3, o, h1, h7, by omega, fun _ => by omega, ?_, hw⟩
  rw [Nat.add_sub_cancel_left]
  have := hr.2 (y ++ O1) T3 T2 O2 h8
  rwa [List.append_assoc y O1 O2] at this

/-- The letters of a clean piece go over to the gap before it. -/
theorem LC.shift {s : Sg} {y u a w : Wd} {k n j : Nat} {T' : Tape} (h : LC s (y ++ u) 0 .fin k n j a w T') :
    ∃ o, n ≤ j ∧ (n < k → n < j) ∧ PR (j - n) ⟨s.md, s.m, s.b ++ y, pc u fT⟩ o T' ∧ w = a ++ o := by
  obtain ⟨T1, O, T2, o, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨_, rfl, rfl⟩ := h2
  have h1 : T2 = fT := h1
  subst h1
  refine ⟨o, h3, h4, ?_, h6⟩
  rw [List.append_nil] at h5
  generalize j - n = q at h5
  cases q with
  | zero =>
    obtain ⟨g1, g2, rfl⟩ := h5
    refine ⟨g1, g2, ?_⟩
    simp only [TN, ← List.append_assoc, pc_append]
  | succ q =>
    refine h5.pre (o1 := []) (Nat.succ_pos _) fun L => ?_
    have := act_shift s.md s.m (s.b ++ y) u fT rfl L
    rwa [List.append_assoc] at this

/-- The visits owed are made. -/
theorem LC.paid {s : Sg} {b a w : Wd} {d k n j i : Nat} {z z' : Ch} {T' : Tape} (hi : i ≤ d)
    (hp : ∀ T, D z' T → ∃ T0 o, D z T0 ∧ Rsp i T0 o T ∧ b = o) (h : LC s b (d - i) z' k n j a w T') :
    LC s [] d z k n j a w T' := by
  obtain ⟨T1, O, T2, o, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨T0, _, h7, h8, rfl⟩ := hp _ h1
  have := h8.add h2
  rw [show i + (d - i) = d by omega] at this
  exact ⟨T0, _, T2, o, h7, this, h3, h4, by simpa using h5, h6⟩

theorem bnil_w : bnil.w = [] := rfl

theorem isFin_ok {z : Ch} (h : isFin z = true) : z = .fin := by
  cases z <;> simp [isFin] at h ⊢

theorem app_tail' (a : Wd) (ha : a ≠ []) (L : Tape) : app a.tail L = tail (app a L) := by
  cases a with
  | nil => exact absurd rfl ha
  | cons x a => rfl

theorem rawRest_ok {s : Sg} {y c : Wd} (h : rawRest s y = some c) (hs : s.md = .rest) (L : Tape) :
    Reach (act s.md s.m L (s.b ++ y) fT) ⟨L, cons false (app c blank), .E⟩ := by
  unfold rawRest at h
  have := rawL_ok _ _ _ _ _ h L
  rw [hs]
  simp only [app_cons, app_append, app_cellsL] at this
  rw [app_tail' _ (by simp [cellsL]), app_cellsL] at this
  exact this

theorem pull_loop : ∀ f, (∀ ch k acc acc' ch' j, pull f ch k acc = some (acc', ch', j) → ∀ T', D ch' T' →
      ∃ T o, D ch T ∧ Rsp j T o T' ∧ acc'.w = acc.w ++ o) ∧
    (∀ s y d z k n acc acc' ch' j, pull.loop f s y d z k n acc = some (acc', ch', j) → ∀ T', D ch' T' →
      LC s (den y) d z k n j acc.w acc'.w T') := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro ch k acc acc' ch' j h; unfold pull at h; cases h
    · intro s y d z k n acc acc' ch' j h; unfold pull.loop at h; cases h
  | succ f ih =>
    refine ⟨?_, ?_⟩
    · intro ch k acc acc' ch' j h T' hT
      cases ch with
      | fin =>
        unfold pull at h; cases h
        have hT : T' = fT := hT
        subst hT
        refine ⟨fT, rpt zo k, rfl, fin_rsp k, ?_⟩
        split
        · exact push_ok _ _
        · exact pushRun_ok _ _ _
      | clean z i =>
        unfold pull at h; cases h
        have hT : T' = _ := hT
        subst hT
        exact ⟨_, [], rfl, clean_rsp z i k, by simp⟩
      | raw c =>
        unfold pull at h
        split at h
        · rename_i hc
          have hc := app_head _ hc
          rw [Option.map_eq_some_iff] at h
          obtain ⟨⟨z, i⟩, h1, h2⟩ := h
          cases h2
          obtain ⟨_, h3⟩ := rawN_ok _ _ _ _ _ h1 hc
          exact ⟨_, [], ⟨rfl, hc⟩, h3 T' hT, by simp⟩
        · cases h
      | node s y d z =>
        unfold pull at h
        split at h
        · rename_i hs
          obtain ⟨T1, O, T2, o, h1, h2, _, _, h5, h6⟩ := ih.2 _ _ _ _ _ _ _ _ _ _ h T' hT
          exact ⟨_, o, ⟨hs, T1, O, T2, h1, h2, rfl⟩, h5.rsp hs, h6⟩
        · cases h
    · intro s y d z k n acc acc' ch' j h T' hT
      unfold pull.loop at h
      split at h
      · -- enough passes
        split at h
        · rename_i hk hs
          cases h
          obtain ⟨_, T1, O, T2, h1, h2, h3⟩ := hT
          refine ⟨T1, O, T2, [], h1, h2, Nat.le_refl _, fun _ => by omega, ?_, by simp⟩
          rw [Nat.sub_self]; exact ⟨hs, rfl, h3⟩
        · cases h
      rename_i hk
      try simp only at h
      split at h
      · -- close to the free end
        rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hz, hs⟩, _⟩ := hc
        have hz := isFin_ok hz
        subst hz
        have hs : s.md = .rest := by simpa using hs
        split at h
        · rename_i c hr
          split at h
          · rename_i hh
            cases h
            obtain ⟨rfl, h0⟩ := hT
            refine ⟨fT, rpt zo d, fT, [], rfl, fin_rsp d, by omega, fun _ => by omega, ?_, by simp⟩
            rw [Nat.add_sub_cancel_left]
            refine ⟨[], _, [], h0, fun L => ?_, ⟨h0, rfl, rfl⟩, rfl⟩
            rw [trim_ok]
            exact rawRest_ok hr hs L
          · cases h
        · cases h
      generalize hg : go (isFin z) (k - n) FU s 0 0 [] = q at h
      obtain ⟨s1, v, p, o⟩ := q
      simp only at h
      have hw : (if o.isEmpty = true then acc else acc.push o.reverse).w = acc.w ++ o.reverse := by
        split
        · rename_i he
          have he : o = [] := by simpa using he
          subst he; simp
        · exact push_ok _ _
      split at h
      · -- the last pass
        rename_i hk2
        split at h
        · rename_i hs
          cases h
          obtain ⟨dv, dp, dl, h0, h1, h2, h3, h4⟩ := go_end _ _ _ _ _ _ _ _ _ _ _ hg (by omega) (by omega)
          rw [Nat.zero_add] at h1 h2
          subst h1 h2
          obtain ⟨_, T1, O, T2, g1, g2, g3⟩ := hT
          refine LC.done h4 h0 ⟨T1, O, T2, g1, g2, g3⟩ ?_
          rw [hw, h3]; simp
        · cases h
      rename_i hk2
      obtain ⟨dv, dp, dl, h1, h2, h3, h4⟩ := go_ok _ _ _ _ _ _ _ _ _ _ _ hg
      rw [Nat.zero_add] at h1 h2
      subst h1 h2
      have h3 : o.reverse = dl := by simpa using h3
      subst h3
      refine LC.step (x := []) h4 (by omega) ?_
      rw [← hw]
      generalize (if o.isEmpty = true then acc else acc.push o.reverse) = acc1 at h ⊢
      generalize d + v = d1 at h ⊢
      generalize n + p = n1 at h hk2 ⊢
      split at h
      · -- letters from the gap
        rename_i u c y' _
        have h5 : ∀ {j : Nat} (T' : Tape), 1 ≤ c → LC ⟨s1.md, s1.m, s1.b ++ u⟩ (den ((u, c - 1) :: y')) d1 z k n1 j acc1.w acc'.w T' →
            LC s1 (den ((u, c) :: y')) d1 z k n1 j acc1.w acc'.w T' := by
          intro j T' hc hl
          have := hl.feed
          simp only [den] at this ⊢
          rw [← List.append_assoc] at this
          obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          exact this
        split at h
        · have := ih.2 _ _ _ _ _ _ _ _ _ _ h T' hT
          simpa only [den] using this.feed
        · rename_i hc
          split at h
          · exact h5 _ (by omega) (ih.2 _ _ _ _ _ _ _ _ _ _ h T' hT)
          · rename_i i v p o2 hp
            try simp only at h
            generalize hrr : (if p = 0 then c / i else min (c / i) ((k - n1 - 1) / p)) = r at h
            split at h
            · exact h5 _ (by omega) (ih.2 _ _ _ _ _ _ _ _ _ _ h T' hT)
            · rename_i hr
              have hp : per s1 u 6 0 s1 0 0 [] = some (i, v, p, o2) := by
                split at hp
                · cases hp
                · exact hp
              obtain ⟨hi, hq⟩ := per_ok _ _ _ _ _ _ _ _ _ _ _ _ hp (.zero s1)
              have hrc : i * r ≤ c := by
                have : r ≤ c / i := by
                  rw [← hrr]; split
                  · exact Nat.le_refl _
                  · exact Nat.min_le_left _ _
                calc i * r ≤ i * (c / i) := Nat.mul_le_mul_left _ this
                  _ ≤ c := Nat.mul_div_le _ _
              have := ih.2 _ _ _ _ _ _ _ _ _ _ h T' hT
              rw [pushRun_ok] at this
              have := LC.step (hq.rpt r) (by omega) this
              simp only [den] at this ⊢
              rw [rpt_mul, ← List.append_assoc, ← rpt_add, Nat.mul_comm r i,
                show i * r + (c - i * r) = c by omega] at this
              exact this
      · -- visits owed
        split at h
        · cases h
        split at h
        · cases h
        rename_i b z' i hp
        try simp only at h
        have hb : den b.flush.reverse = b.w := by rw [den_reverse, flush_ok]
        have hpp : ∀ T, D z' T → ∃ T0 o, D z T0 ∧ Rsp i T0 o T ∧ b.w = o := by
          intro T hT
          obtain ⟨T0, o, g1, g2, g3⟩ := ih.1 _ _ _ _ _ _ hp T hT
          rw [bnil_w, List.nil_append] at g3
          exact ⟨T0, o, g1, g2, g3⟩
        split at h
        · rename_i hi
          subst hi
          split at h
          · rename_i w e
            have := ih.2 _ _ _ _ _ _ _ _ _ _ h T' hT
            rw [den_append, hb] at this
            have h9 : den [(w, 1), (zo, e)] = w ++ rpt zo e := by simp [den, rpt]
            rw [h9] at this
            obtain ⟨o, g1, g2, g3, g4⟩ := this.shift
            refine LC.paid (Nat.le_refl _) hpp ?_
            rw [Nat.sub_self]
            refine ⟨_, [], _, o, rfl, ⟨pc_head _ _ rfl, rfl, rfl⟩, g1, g2, ?_, g4⟩
            rw [List.append_nil]; exact g3
          · refine LC.paid (Nat.le_refl _) hpp ?_
            rw [Nat.sub_self]
            have := ih.2 _ _ _ _ _ _ _ _ _ _ h T' hT
            rwa [hb] at this
        · split at h
          · refine LC.paid (by omega) hpp ?_
            have := ih.2 _ _ _ _ _ _ _ _ _ _ h T' hT
            rwa [hb] at this
          · cases h

/-! ## The left part of the tape, and the whole run -/

theorem pull_ok {f : Nat} {ch ch' : Ch} {k j : Nat} {acc acc' : Back} (h : pull f ch k acc = some (acc', ch', j))
    {T' : Tape} (hT : D ch' T') : ∃ T o, D ch T ∧ Rsp j T o T' ∧ acc'.w = acc.w ++ o :=
  (pull_loop f).1 _ _ _ _ _ _ h T' hT

/-- The configuration that `t` stands for. -/
def Den (t : Top) (c : Cfg S) : Prop :=
  ∃ T1 O T2, D t.z T1 ∧ Rsp t.d T1 O T2 ∧ c = ⟨app t.l blank, app t.r (tail (pc (den t.y ++ O) T2)), t.q⟩

theorem step1_ok {l r l' r' : Wd} {q q' : S} (h : st1 l r q = some (l', r', q')) (R : Tape) :
    Reach ⟨app l blank, app r R, q⟩ ⟨app l' blank, app r' R, q'⟩ := by
  unfold st1 at h
  split at h
  · cases h
  · rename_i r c r1
    simp only at h
    have hl : app l blank = cons (l.headD false) (app l.tail blank) := app_blank_cons l
    split at h <;> cases h
    all_goals first
      | exact ⟨1, rfl⟩
      | (rw [hl]; exact ⟨1, rfl⟩)

theorem rawC_ok (g : Nat) : ∀ (f i : Nat) (l r : Wd) (q : S) (l' r' : Wd) (q' : S), rawC g f i l r q = some (l', r', q') →
    ∀ R, Reach ⟨app l blank, app r R, q⟩ ⟨app l' blank, app r' R, q'⟩
  | 0, _, _, _, _, _, _, _, h, _ => by cases h
  | f + 1, i, l, r, q, l', r', q', h, R => by
    unfold rawC at h
    split at h
    · cases h; exact .rfl'
    · split at h
      · cases h
      · rename_i hs
        exact (step1_ok hs R).trans (rawC_ok g f _ _ _ _ _ _ _ h R)

theorem force_ok {t t' : Top} (h : force t = some t') {c : Cfg S} (hc : Den t' c) : Den t c := by
  unfold force at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i b z' j hp
  simp only at h
  have hb : den b.flush.reverse = b.w := by rw [den_reverse, flush_ok]
  have pay : ∀ T1 O T2, j ≤ t.d → D z' T1 → Rsp (t.d - j) T1 O T2 →
      ∃ T0, D t.z T0 ∧ Rsp t.d T0 (b.w ++ O) T2 := by
    intro T1 O T2 hj h1 h2
    obtain ⟨T0, o, g1, g2, g3⟩ := pull_ok hp h1
    rw [bnil_w, List.nil_append] at g3
    have := g2.add h2
    rw [show j + (t.d - j) = t.d by omega] at this
    rw [g3]; exact ⟨T0, g1, this⟩
  split at h
  · rename_i hj
    split at h
    · rename_i w i
      cases h
      obtain ⟨T1, O, T2, h1, ⟨_, rfl, rfl⟩, rfl⟩ := hc
      have h1 : T2 = fT := h1
      subst h1
      obtain ⟨T0, g1, g2⟩ := pay (pc (w ++ rpt zo i) fT) [] _ (by omega) rfl
        (by rw [hj, Nat.sub_self]; exact ⟨pc_head _ _ rfl, rfl, rfl⟩)
      refine ⟨T0, _, _, g1, g2, ?_⟩
      simp [den_append, hb, den, rpt, pc_append]
    · cases h
      obtain ⟨T1, O, T2, h1, h2, rfl⟩ := hc
      obtain ⟨T0, g1, g2⟩ := pay T1 O T2 (by omega) h1 (by rw [hj, Nat.sub_self]; exact h2)
      refine ⟨T0, _, _, g1, g2, ?_⟩
      simp [den_append, hb]
  · split at h
    · cases h
      obtain ⟨T1, O, T2, h1, h2, rfl⟩ := hc
      obtain ⟨T0, g1, g2⟩ := pay T1 O T2 (by omega) h1 h2
      refine ⟨T0, _, _, g1, g2, ?_⟩
      simp [den_append, hb]
    · cases h

/-- The cells of a break and of letters behind it, up to the next letter. -/
theorem block_cells (m : Nat) (b : Wd) (X : Tape) (hX : X 0 = true) :
    app (cells (false :: ones m) ++ (cells b ++ [true]).tail) (tail X) = pc (false :: ones m) (tail (pc b X)) := by
  rw [app_append, app_cells, app_tail' _ (by simp), app_append, app_cells]
  show pc _ (tail (pc b (cons true (tail X)))) = _
  rw [cons_tail X hX]

theorem demote_ok {t t' : Top} (h : demote t = some t') (hr : t.r = []) (hy : t.y = []) (hd : t.d = 0) {c : Cfg S}
    (hc : Den t' c) : Den t c := by
  unfold demote at h
  split at h
  · rename_i m b y d z hz
    cases h
    obtain ⟨T1, O, T2, h1, h2, rfl⟩ := hc
    refine ⟨TN m (b ++ (den y ++ O)) T2, [], TN m (b ++ (den y ++ O)) T2, ?_, ?_, ?_⟩
    · rw [hz]; exact ⟨rfl, T1, O, T2, h1, h2, rfl⟩
    · rw [hd]; exact ⟨rfl, rfl, rfl⟩
    · rw [hr, hy]
      have := block_cells m b (pc (den y ++ O) T2) (pc_head _ _ h2.last)
      have e : TN m (b ++ (den y ++ O)) T2
          = app (cells (false :: ones m) ++ (cells b ++ [true]).tail) (tail (pc (den y ++ O) T2)) := by
        rw [this]; simp only [TN, pc_append b]
      rw [e]
      rfl
  · cases h

theorem cells_append (u v : Wd) : cells (u ++ v) = cells u ++ cells v := by
  induction u with
  | nil => rfl
  | cons x u ih => simp only [List.cons_append, cells, ih]

theorem promote_ok {t t' : Top} (h : promote t = some t') {c : Cfg S} (hc : Den t' c) : Den t c := by
  unfold promote at h
  split at h
  · rename_i rr hr
    split at h
    rename_i vr rest hu
    simp only at h
    split at h
    · rename_i hq
      cases h
      obtain ⟨hm, hq⟩ := hq
      generalize (List.takeWhile id vr).length = m at hc hq hm
      generalize (List.drop (m + 1) vr).reverse = y1 at hc hq
      generalize List.reverse _ = b at hc hq
      obtain ⟨_, _, T3, ⟨_, T1, O, T2, h1, h2, rfl⟩, ⟨_, rfl, rfl⟩, rfl⟩ := hc
      refine ⟨T1, O, T2, h1, h2, ?_⟩
      rw [hr, hq]
      have := block_cells m b (pc (den t.y ++ O) T2) (pc_head _ _ h2.last)
      have h9 : app (false :: (cells (y1 ++ false :: ones m) ++ (cells b ++ [true]).tail)) (tail (pc (den t.y ++ O) T2))
          = cons false (pc y1 (TN m (b ++ (den t.y ++ O)) T2)) := by
        rw [cells_append, List.append_assoc, app_cons, app_append, app_cells, this]
        simp only [TN, pc_append b]
      rw [h9]
      simp only [den, rpt, List.append_nil, app_cons, app_nil]
      rw [cons_tail _ (pc_head _ _ rfl)]
    · cases h
  · cases h

theorem feedR_ok (u : Wd) (X : Tape) (hX : X 0 = true) : app (feedR u) (tail X) = tail (pc u X) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    show cons (!x) (cons true (app (feedR u) (tail X))) = cons (!x) (pc u X)
    rw [ih, cons_tail _ (pc_head _ _ hX)]

theorem turn_ok {g g' : Nat} {t t' : Top} (h : turn g t = some (t', g')) {c' : Cfg S} (hc : Den t' c') :
    ∃ c, Den t c ∧ Reach c c' := by
  unfold turn at h
  split at h
  · cases h
  rename_i l r q hraw
  simp only at h
  -- it is enough to come from the window after the plain steps
  suffices H : ∃ c, Den { t with l := l, r := r, q := q } c ∧ Reach c c' by
    obtain ⟨_, ⟨T1, O, T2, h1, h2, rfl⟩, h3⟩ := H
    exact ⟨_, ⟨T1, O, T2, h1, h2, rfl⟩, (rawC_ok _ _ _ _ _ _ _ _ _ hraw _).trans h3⟩
  split at h
  · rename_i hr
    have hr : r = [] := by simpa using hr
    subst hr
    split at h
    · rename_i l'
      split at h
      · split at h
        · rename_i u e y' hy
          split at h
          · rename_i he
            cases h
            obtain ⟨T1, O, T2, h1, h2, rfl⟩ := hc
            refine ⟨_, ⟨T1, O, T2, h1, h2, rfl⟩, ?_⟩
            rw [hy, he]; exact .rfl'
          · rename_i he
            cases h
            obtain ⟨T1, O, T2, h1, h2, rfl⟩ := hc
            refine ⟨_, ⟨T1, O, T2, h1, h2, rfl⟩, ?_⟩
            obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
            rw [hy]
            simp only [den, rpt, List.append_assoc, app_nil, Nat.add_sub_cancel]
            rw [pc_append u, feedR_ok _ _ (pc_head _ _ h2.last)]
            exact .rfl'
        · rename_i hy
          split at h
          · rename_i hd
            rw [Option.map_eq_some_iff] at h
            obtain ⟨t1, h1, h2⟩ := h
            cases h2
            exact ⟨c', demote_ok h1 rfl hy hd hc, .rfl'⟩
          · rw [Option.map_eq_some_iff] at h
            obtain ⟨t1, h1, h2⟩ := h
            cases h2
            exact ⟨c', force_ok h1 hc, .rfl'⟩
      · cases h
        obtain ⟨T1, O, T2, h1, h2, rfl⟩ := hc
        obtain ⟨T3, O1, O2, h3, ⟨o, T4, _, h4, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := Rsp.split h2
        refine ⟨_, ⟨T1, O1, T3, h1, h3, rfl⟩, ?_⟩
        simp only [app_nil, app_cons, List.append_nil]
        refine (rp _ _ _ h4.1).trans ((h4.2.2 _).trans ?_)
        rw [← pl_append, cons_tail _ (pc_head _ _ h4.2.1), ← List.append_assoc]
        exact lp _ _ _
    · cases h
  · cases h
    refine ⟨c', ?_, .rfl'⟩
    cases hp : promote { t with l := l, r := r, q := q } with
    | none => rw [hp] at hc; exact hc
    | some t1 => rw [hp] at hc; exact promote_ok hp hc

theorem turns_ok : ∀ (n g : Nat) (t t' : Top), turns n g t = some t' → ∀ c', Den t' c' → ∃ c, Den t c ∧ Reach c c'
  | 0, _, _, _, h, c', hc => by cases h; exact ⟨c', hc, .rfl'⟩
  | n + 1, g, t, t', h, c', hc => by
    unfold turns at h
    split at h
    · rename_i t1 g' ht
      obtain ⟨c1, h1, h2⟩ := turns_ok n g' t1 t' h c' hc
      obtain ⟨c, h3, h4⟩ := turn_ok ht h1
      exact ⟨c, h3, h4.trans h2⟩
    · cases h

theorem forceAll_ok : ∀ (f : Nat) (t t' : Top), forceAll f t = some t' → ∀ c, Den t' c → Den t c
  | 0, _, _, h, _, _ => by cases h
  | f + 1, t, t', h, c, hc => by
    unfold forceAll at h
    split at h
    · cases h; exact hc
    · rw [Option.bind_eq_some_iff] at h
      obtain ⟨t1, h1, h2⟩ := h
      exact force_ok h1 (forceAll_ok f _ _ h2 _ hc)

theorem start_ok : ∀ (f n : Nat) (l r : Wd) (q : S) (t : Top), start f n l r q = some t →
    ∀ c, Den t c → Reach ⟨app l blank, app r blank, q⟩ c
  | 0, _, _, _, _, _, h, _, _ => by cases h
  | f + 1, n, l, r, q, t, h, c, hc => by
    unfold start at h
    split at h
    · rename_i hq
      obtain ⟨_, rfl, rfl⟩ := hq
      cases h
      obtain ⟨_, _, T1, h1, ⟨_, rfl, rfl⟩, rfl⟩ := hc
      have h1 : T1 = fT := h1
      subst h1
      exact .rfl'
    · split at h
      · rename_i l' r' q' hs
        refine Reach.trans ?_ (start_ok f _ _ _ _ _ h c hc)
        have := step1_ok hs blank
        have e : app (if r.isEmpty = true then [false] else r) blank = app r blank := by
          split
          · rename_i hr
            have hr : r = [] := by simpa using hr
            subst hr; exact cons_false_blank
          · rfl
        rwa [e] at this
      · cases h

theorem settle_ok : ∀ (f : Nat) (z z' : Ch), settle f z = some z' → ∀ T, D z' T → D z T
  | 0, _, _, h, _, _ => by cases h
  | f + 1, z, z', h, T, hT => by
    unfold settle at h
    split at h
    · cases h
    · rename_i f' s y d z e
      cases e
      split at h
      · rename_i hd
        rw [Option.map_eq_some_iff] at h
        obtain ⟨z1, h1, rfl⟩ := h
        obtain ⟨g0, T1, O, T2, g1, g2, g3⟩ := hT
        refine ⟨g0, T1, O, T2, settle_ok f _ _ h1 _ g1, ?_, g3⟩
        rw [hd]; exact g2
      split at h
      · cases h
      rename_i b z1 j hp
      simp only at h
      have hb : den b.flush.reverse = b.w := by rw [den_reverse, flush_ok]
      have pay : ∀ T1 O T2, j ≤ d → D z1 T1 → Rsp (d - j) T1 O T2 →
          ∃ T0, D z T0 ∧ Rsp d T0 (b.w ++ O) T2 := by
        intro T1 O T2 hj h1 h2
        obtain ⟨T0, o, g1, g2, g3⟩ := pull_ok hp h1
        rw [bnil_w, List.nil_append] at g3
        have := g2.add h2
        rw [show j + (d - j) = d by omega] at this
        rw [g3]; exact ⟨T0, g1, this⟩
      split at h
      · rename_i hj
        split at h
        · rename_i w i
          obtain ⟨g0, T1, O, T2, h1, ⟨_, rfl, rfl⟩, rfl⟩ := settle_ok f _ _ h _ hT
          have h1 : T2 = fT := h1
          subst h1
          obtain ⟨T0, g1, g2⟩ := pay (pc (w ++ rpt zo i) fT) [] _ (by omega) rfl
            (by rw [hj, Nat.sub_self]; exact ⟨pc_head _ _ rfl, rfl, rfl⟩)
          refine ⟨g0, T0, _, _, g1, g2, ?_⟩
          simp [den_append, hb, den, rpt, pc_append, TN]
        · obtain ⟨g0, T1, O, T2, h1, h2, rfl⟩ := settle_ok f _ _ h _ hT
          obtain ⟨T0, g1, g2⟩ := pay T1 O T2 (by omega) h1 (by rw [hj, Nat.sub_self]; exact h2)
          refine ⟨g0, T0, _, _, g1, g2, ?_⟩
          simp [den_append, hb]
      · split at h
        · obtain ⟨g0, T1, O, T2, h1, h2, rfl⟩ := settle_ok f _ _ h _ hT
          obtain ⟨T0, g1, g2⟩ := pay T1 O T2 (by omega) h1 h2
          refine ⟨g0, T0, _, _, g1, g2, ?_⟩
          simp [den_append, hb]
        · cases h
    · cases h; exact hT

/-! ### A far 1 needs many steps -/

theorem pc_at (v : Wd) (T : Tape) (i : Nat) : pc v T (2 * v.length + i) = T i := by
  induction v with
  | nil => simp [pc]
  | cons x v ih =>
    rw [show 2 * (x :: v).length + i = (2 * v.length + i) + 1 + 1 by simp; omega]
    exact ih

theorem app_at (r : Wd) (T : Tape) (i : Nat) : app r T (r.length + i) = T i := by
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [show (x :: r).length + i = (r.length + i) + 1 by simp; omega]
    exact ih

theorem rpt_length (w : Wd) (k : Nat) : (rpt w k).length = w.length * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rpt, List.length_append, ih, Nat.mul_succ, Nat.add_comm]

theorem lenR_ok : ∀ y : List Run, (den y).length = lenR y
  | [] => rfl
  | (w, k) :: y => by rw [den, List.length_append, rpt_length, lenR_ok y, lenR]

theorem tail_pc_at (v : Wd) (T : Tape) (i : Nat) (h : 1 ≤ v.length) (hT : T i = true) :
    tail (pc v T) (2 * v.length + i - 1) = true := by
  show pc v T (2 * v.length + i - 1 + 1) = true
  rw [show 2 * v.length + i - 1 + 1 = 2 * v.length + i by omega, pc_at]; exact hT

theorem posC_ok : ∀ (z : Ch) (p : Nat), posC z = some p → ∃ T, D z T ∧ T 0 = true ∧ T p = true
  | .fin, p, h => by cases h; exact ⟨fT, rfl, rfl, rfl⟩
  | .clean w k, p, h => by cases h; exact ⟨_, rfl, pc_head _ _ rfl, pc_head _ _ rfl⟩
  | .raw c, p, h => by
    unfold posC at h
    split at h
    · rename_i hc
      cases h
      exact ⟨_, ⟨rfl, app_head _ hc⟩, app_head _ hc, app_head _ hc⟩
    · cases h
  | .node s y d z, p, h => by
    unfold posC at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      rw [Option.map_eq_some_iff] at h
      obtain ⟨p, h4, rfl⟩ := h
      obtain ⟨T, g1, g2, g3⟩ := posC_ok z p h4
      refine ⟨TN s.m (s.b ++ (den y ++ [])) T, ⟨h1, T, [], T, g1, ?_, rfl⟩, rfl, ?_⟩
      · rw [h2]; exact ⟨g2, rfl, rfl⟩
      · have e : (false :: ones s.m).length = s.m + 1 := by simp [ones]
        rw [← e]
        unfold TN
        rw [pc_at]
        have := tail_pc_at (s.b ++ (den y ++ [])) T p (by simp [lenR_ok]; omega) g3
        simpa [lenR_ok] using this
    · cases h

theorem blank_reach : ∀ (n : Nat) (c c' : Cfg S) (k : Nat), steps tr n c = some c' →
    (∀ i, k ≤ i → c.l i = false) → (∀ i, k < i → c.r i = false) →
    (∀ i, k + n ≤ i → c'.l i = false) ∧ (∀ i, k + n < i → c'.r i = false)
  | 0, c, c', k, h, h1, h2 => by cases h; exact ⟨h1, h2⟩
  | n + 1, c, c', k, h, h1, h2 => by
    unfold steps at h
    split at h
    · cases h
    · rename_i c1 hs
      have := blank_reach n c1 c' (k + 1) h ?_ ?_
      · rw [show k + (n + 1) = k + 1 + n by omega]; exact this
      · intro i hi
        unfold TM.step at hs
        split at hs <;> cases hs
        · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          exact h1 i (by omega)
        · exact h1 (i + 1) (by omega)
      · intro i hi
        unfold TM.step at hs
        split at hs <;> cases hs
        · exact h2 (i + 1) (by omega)
        · obtain ⟨i, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
          exact h2 (i + 1) (by omega)

/-- **The run of `far` is a run of the machine**: no halt from blank tape in the first `P` steps. -/
theorem far_ok {i n P : Nat} (h : far i n P = true) : ∃ c, steps tr P (blankCfg .A) = some c := by
  unfold far at h
  split at h
  · cases h
  rename_i t0 h0
  split at h
  · cases h
  rename_i t h1
  split at h
  · cases h
  rename_i p h2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h3, h4⟩, h5⟩ := h
  rw [Option.bind_eq_some_iff] at h1 h2
  obtain ⟨t1, h1, h1'⟩ := h1
  obtain ⟨z, h2, h2'⟩ := h2
  obtain ⟨T, g1, g2, g3⟩ := posC_ok _ _ h2'
  have g1 := settle_ok _ _ _ h2 _ g1
  have hc : Den t _ := ⟨T, [], T, g1, by rw [h3]; exact ⟨g2, rfl, rfl⟩, rfl⟩
  obtain ⟨c1, g4, g5⟩ := turns_ok _ _ _ _ h1 _ (forceAll_ok _ _ _ h1' _ hc)
  obtain ⟨m, hm⟩ := (start_ok _ _ _ _ _ _ h0 _ g4).trans g5
  have hb := (blank_reach m _ _ 0 hm (fun _ _ => rfl) (fun _ _ => rfl)).2
  have h6 : app t.r (tail (pc (den t.y ++ []) T)) (t.r.length + (2 * lenR t.y + p - 1)) = true := by
    rw [app_at]
    have := tail_pc_at (den t.y ++ []) T p (by simp [lenR_ok]; omega) g3
    simpa [lenR_ok] using this
  have h7 : t.r.length + (2 * lenR t.y + p - 1) ≤ m := by
    apply Classical.byContradiction
    intro hlt
    have := hb (t.r.length + (2 * lenR t.y + p - 1)) (by omega)
    simp only at this
    rw [h6] at this
    cases this
  obtain ⟨e, rfl⟩ : ∃ e, m = P + e := ⟨m - P, by omega⟩
  exact steps_le tr hm

end TM.Breaks
