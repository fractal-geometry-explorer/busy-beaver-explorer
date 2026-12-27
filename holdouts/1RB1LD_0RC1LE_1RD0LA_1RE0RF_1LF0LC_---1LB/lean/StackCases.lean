import CountRun

/-!
# From a number put away to the next arrival: the cases

`FrontSteps.put_away` leads 16 fronts to `P (0,3)^J Q (0,3)^r (2,M) END e`, with `P`, `Q` from one of the four `loops`.
A case fixes the loop, the rest r, the end e, `J = c + a j` and `M = b + 12 n + d j`, for all n and j.  `Case.next` runs it
with `CountRun.run` to the next arrival; `Case.ok`: the machine gets there.
-/

namespace H180047.StackCases

open TM CrossRun VRule FrontSteps CountRun

local notation "O" => false
local notation "I" => true

/-! ## Arrivals with counts -/

/-- A block of `n` equal pairs `(z, c)`: `(z, c, n)`. -/
abbrev Block (α : Type) := Nat × α × α

/-- The cells of blocks in front of a tape. -/
def blocks : List (Block Nat) → Tape → Tape
  | [], s => s
  | (z, c, n) :: t, s => rep n (pair (z, c)) (blocks t s)

/-- `1^(f+4) FRONT (0,3)^k (2,m) END e` where the front is a list of blocks; head in state F on the leftmost 1. -/
def arrivalB (f : Nat) (front : List (Block Nat)) (k m e : Nat) : Config :=
  ⟨blank, app (ones (f + 4)) (blocks front (rep k V (app [O, O, O] (rep (m + 3) [I] (app (word (END e)) blank))))), .F⟩

/-- The same with counts. -/
structure Arr where
  f : Nat
  front : List (Block Cnt)
  k : Cnt
  m : Cnt
  deriving DecidableEq, Repr

def Arr.cfg (a : Arr) (e : Nat) (v : Nat × Nat) : Config :=
  arrivalB a.f (a.front.map fun x => (x.1, x.2.1.ev v, x.2.2.ev v)) (a.k.ev v) (a.m.ev v) e

/-! ## Writing an arrival as items, and comparing two sides -/

def zs (n : Nat) : List Bool := List.replicate n false

def put : List (Block Cnt) → List It → Option (List It)
  | [], s => some s
  | (z, c, n) :: t, s =>
    match put t s with
    | none => none
    | some s =>
      if c.a = 0 ∧ c.b = 0 then
        if n.a = 0 ∧ n.b = 0 then some (lay (copies n.c (pair (z, c.c))) s) else some (.r (pair (z, c.c)) n :: s)
      else if n = ⟨1, 0, 0⟩ then some (lay (zs (z + 1)) (.r [I] (c.add ⟨3, 0, 0⟩) :: s)) else none

theorem put_ok (v B) : ∀ {l s t}, put l s = some t → CountRun.den v B t = blocks (l.map fun x => (x.1, x.2.1.ev v, x.2.2.ev v)) (CountRun.den v B s)
  | [], s, t, h => by simp only [put, Option.some.injEq] at h; subst h; rfl
  | (z, c, n) :: l, s, t, h => by
    simp only [put] at h
    split at h
    · simp at h
    · next u hu =>
      have ih := put_ok v B hu
      simp only [List.map_cons, blocks, ← ih]
      split at h
      · next hc =>
        have e : c.ev v = c.c := by simp [Cnt.ev, hc]
        split at h
        · next hn =>
          simp only [Option.some.injEq] at h; subst h
          have e2 : n.ev v = n.c := by simp [Cnt.ev, hn]
          rw [den_lay, copies_ok, e, e2]
        · simp only [Option.some.injEq] at h; subst h
          simp only [CountRun.den, e]
      · split at h
        · next hn =>
          simp only [Option.some.injEq] at h; subst h; subst hn
          simp only [den_lay, CountRun.den, Cnt.ev_add]
          rw [show Cnt.ev v ⟨1, 0, 0⟩ = 1 by simp [Cnt.ev], show Cnt.ev v ⟨3, 0, 0⟩ = 3 by simp [Cnt.ev]]
          show _ = app (pair (z, c.ev v)) _
          simp only [pair, ← app_app, zs, rep_ones, rep_zero]
        · simp at h

def Arr.items (a : Arr) (e : Nat) : Option (List It) :=
  (put a.front (.r V a.k :: lay [O, O, O] (.r [I] (a.m.add ⟨3, 0, 0⟩) :: lay (word (END e)) []))).map (lay (ones (a.f + 4)))

theorem Arr.items_ok {a : Arr} {e s} (h : a.items e = some s) (v) : (⟨blank, CountRun.den v blank s, .F⟩ : Config) = a.cfg e v := by
  simp only [Arr.items, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  simp only [den_lay, put_ok v blank ht, CountRun.den, Cnt.ev_add, Arr.cfg, arrivalB]
  rw [show Cnt.ev v ⟨3, 0, 0⟩ = 3 by simp [Cnt.ev]]

/-- A cell in front; it goes behind a run whose word ends with it. -/
def push (b : Bool) : List It → List It
  | .r w k :: t =>
    if w.getLast? = some b then
      let w' := b :: w.dropLast
      let g := runs true w' 2000 k (.c b :: t)
      .r w' g.1 :: g.2
    else .c b :: .r w k :: t
  | [] => if b then [.c b] else []
  | s => .c b :: s

theorem push_ok (v b) : ∀ s, CountRun.den v blank (push b s) = cons b (CountRun.den v blank s)
  | .r w k :: t => by
    simp only [push]
    split
    · next h =>
      obtain ⟨hw, h⟩ := List.getLast?_eq_some_iff.1 h
      subst h
      simp only [CountRun.den, List.dropLast_concat]
      rw [← runs_ok]
      exact (rep_rotate (k.ev v) [b] (hw ++ [b]) (b :: hw) (by simp) (CountRun.den v blank t)).symm
    · rfl
  | [] => by cases b <;> simp [push, CountRun.den, cons_false_blank]
  | .c _ :: _ => rfl

/-- The shortest word that `w` is a power of, and the power. -/
def prim (w : List Bool) : List Bool × Nat :=
  ((List.range w.length).findSome? fun d => (mult (w.take (d + 1)) w).map fun n => (w.take (d + 1), n)).getD (w, 1)

theorem prim_ok (w k s) : rep k w s = rep (k * (prim w).2) (prim w).1 s := by
  unfold prim
  cases h : (List.range w.length).findSome? fun d => (mult (w.take (d + 1)) w).map fun n => (w.take (d + 1), n) with
  | none => simp
  | some x =>
    obtain ⟨d, -, hd⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.map_eq_some_iff] at hd
    obtain ⟨n, hn, rfl⟩ := hd
    exact mult_ok hn k s

/-- Every run as far to the left as it goes, with all copies that stand behind it. -/
def canon : List It → List It
  | [] => []
  | .c b :: t => push b (canon t)
  | .r w k :: t =>
    let p := prim w
    let g := runs true p.1 2000 (k.mul p.2) (canon t)
    .r p.1 g.1 :: g.2

theorem canon_ok (v) : ∀ s, CountRun.den v blank (canon s) = CountRun.den v blank s
  | [] => rfl
  | .c b :: t => by rw [canon, push_ok, canon_ok v t]; rfl
  | .r w k :: t => by
    simp only [canon, CountRun.den]
    rw [← runs_ok, Cnt.ev_mul, canon_ok v t, ← prim_ok]

/-! ## Reading an arrival off a tape (nothing is proved about this; the result is checked) -/

/-- Runs rewritten so that their words start with 0 and end with 1, or are a single 1. -/
def turn : Nat → List It → List It
  | f + 1, .c b :: t => .c b :: turn f t
  | f + 1, .r w k :: t =>
    let (w, n) := prim w
    let k := k.mul n
    let split (x : List Bool) := lay x (mk (w.drop x.length ++ x) k.pred (lay (w.drop x.length) t))
    if w = [I] then .r w k :: turn f t
    else match w.head?, w.getLast? with
      | some true, _ => turn f (split (w.takeWhile id))
      | _, some false => turn f (split (w.takeWhile not))
      | _, _ => .r w k :: turn f t
  | _, s => s

/-- Pairs `(z, c)` with counts. -/
def pairsOf : Nat → List It → Option (List (Block Cnt))
  | _, [] => some []
  | 0, _ => none
  | f + 1, .r w k :: t =>
    match pairsOf f (lay w []) with
    | some ((z, c, n) :: []) => (pairsOf f t).map (add (z, c, k.mul n.c))
    | _ => none
  | f + 1, s =>
    let (z, t) := gather [O] s
    let (m, t) := gather [I] t
    if t = [] ∧ m.zero then some []
    else if m.c < 3 ∨ z.c = 0 then none
    else (pairsOf f t).map (add (z.c - 1, ⟨m.c - 3, m.a, m.b⟩, ⟨1, 0, 0⟩))
where
  /-- equal neighbours are joined -/
  add (x : Block Cnt) : List (Block Cnt) → List (Block Cnt)
    | y :: t => if x.1 = y.1 ∧ x.2.1 = y.2.1 then (x.1, x.2.1, x.2.2.add y.2.2) :: t else x :: y :: t
    | [] => [x]

/-- The arrival with the end e that stands on the tape. -/
def read (e : Nat) (s : List It) : Option Arr :=
  let (f, s) := gather [I] s
  match pairsOf 200 (turn 2000 s), pairsOf 100 (lay (word (END e)) []) with
  | some p, some q =>
    let p := p.reverse
    if q.reverse.isPrefixOf p then
      match p.drop q.length with
      | (2, m, n) :: (0, c, k) :: p =>
        if n = ⟨1, 0, 0⟩ ∧ c = ⟨3, 0, 0⟩ ∧ 4 ≤ f.c ∧ 0 < m.a + m.b then some ⟨f.c - 4, p.reverse, k, m⟩ else none
      | _ => none
    else none
  | _, _ => none

/-- An arrival with the end e, checked. -/
def stop (e : Nat) (c : CountRun.SC) : Option Arr :=
  match read e c.r with
  | some a =>
    match a.items e with
    | some s => if canon s = canon c.r then some a else none
    | none => none
  | none => none

theorem stop_ok {e c a} (h : stop e c = some a) (hl : atLeft c = true) (v) : c.cfg v = a.cfg e v := by
  unfold stop at h
  split at h
  case h_2 => simp at h
  case h_1 a' h1 =>
  split at h
  case h_2 => simp at h
  case h_1 s hs =>
  split at h
  case isFalse => simp at h
  case isTrue h2 =>
  simp only [Option.some.injEq] at h; subst h
  simp only [atLeft, Bool.and_eq_true, beq_iff_eq] at hl
  rw [← Arr.items_ok hs v, ← canon_ok, h2, canon_ok]
  simp only [CountRun.SC.cfg, den_zeros v _ hl.2, hl.1.1]

/-! ## The cases -/

deriving instance DecidableEq for Loop

/-- The loop, the rest r, the end e, `J = c + a j`, `M = b + 12 n + d j`. -/
structure Case where
  l : Loop
  r : Nat
  e : Nat
  c : Nat
  a : Nat
  b : Nat
  d : Nat

def Case.start (x : Case) : CountRun.SC :=
  ⟨[], lay (ones 11 ++ word x.l.ps) (.r V ⟨x.c, 0, x.a⟩ :: lay (word x.l.qs) (lay (copies x.r V)
    (lay [O, O, O] (.r [I] ⟨x.b + 3, 12, x.d⟩ :: lay (word (END x.e)) [])))), .F⟩

/-- The next arrival, and the number of moves that `run` needs. -/
def Case.next (x : Case) : Option Arr := (run (stop ((x.e + 1) % 3)) 40000 x.start).map (·.1)

theorem Case.ok {x : Case} {a : Arr} (h : x.next = some a) (n j : Nat) :
    Reach (stack x.l.ps (x.c + x.a * j) x.l.qs x.r (x.b + 12 * n + x.d * j) (app (word (END x.e)) blank))
      (a.cfg ((x.e + 1) % 3) (n, j)) := by
  simp only [Case.next, Option.map_eq_some_iff] at h
  obtain ⟨⟨a', c⟩, h, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := run_ok h
  rw [← stop_ok h1 h2]
  refine reach_of (h3 (n, j)) ?_ rfl
  simp only [stack, CountRun.SC.cfg, Case.start, den_lay, CountRun.den, Cnt.ev, ← app_app, copies_ok]
  rw [show x.b + 12 * n + x.d * j + 3 = x.b + 3 + 12 * n + x.d * j by omega]
  simp only [Nat.zero_mul, Nat.add_zero]

/-- The way a number is put away, `loops[i]`: the loop, the period of J, what M gains with it, and the residues of J that occur. -/
def ways : List (Loop × Nat × Nat × List Nat) := loops.map fun l =>
  if l.d = 10 then (l, 72, 900, (List.range 12).map (6 * · + 5)) else (l, 6, 60, List.range 6)

/-- The case for given residues: `J = 12 + rho + p j`, `M = 1200 + v + 12 n + d j`. -/
def caseOf (w : Loop × Nat × Nat × List Nat) (r e rho v : Nat) : Case := ⟨w.1, r, e, 12 + rho, w.2.1, 1200 + v, w.2.2.1⟩

/-- All cases with the rest r are solved. -/
def solved (w : Loop × Nat × Nat × List Nat) (r : Nat) : Bool :=
  (List.range 3).all fun e => w.2.2.2.all fun rho => (List.range 12).all fun v => (caseOf w r e rho v).next.isSome

end H180047.StackCases
